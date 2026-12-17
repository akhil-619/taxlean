#!/usr/bin/env python3
"""Heuristic structural extractor for the Income-tax Act, 2025 (as amended by
Finance Act, 2026) and the Finance Act, 2026.

Outputs:
  data/act_structure.json     - machine-readable sections/schedules/refs/checks
  reports/whole_act_audit.md  - human-readable audit report

This is a structural/audit prototype, NOT a legal interpretation. All references
are extracted by text heuristics and should be spot-checked against the source.
"""
from __future__ import annotations

import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ACT_TXT = ROOT / "statutes" / "act-2025-as-amended-by-fa-2026.txt"
FA_TXT = ROOT / "statutes" / "finance-act-2026-gazette.txt"
OUT_JSON = ROOT / "data" / "act_structure.json"
OUT_MD = ROOT / "reports" / "whole_act_audit.md"

MAX_SECTION = 536
ROMAN = r"[IVXLCDM]+"


def read_lines(path: Path) -> list[str]:
    return path.read_text(encoding="utf-8", errors="replace").split("\n")


def prev_nonempty(lines: list[str], i: int) -> str:
    j = i - 1
    while j >= 0 and not lines[j].strip():
        j -= 1
    return lines[j].strip() if j >= 0 else ""


def next_nonempty(lines: list[str], i: int) -> str:
    j = i + 1
    while j < len(lines) and not lines[j].strip():
        j += 1
    return lines[j].strip() if j < len(lines) else ""


# ---------------------------------------------------------------------------
# Act 2025 parsing
# ---------------------------------------------------------------------------

def parse_act(lines: list[str]) -> dict:
    end = next(i for i, l in enumerate(lines) if l.strip() == "SCHEDULE I")

    # Chapter headings at column 0, e.g. "CHAPTER IV".
    chapters = []
    for i, l in enumerate(lines[:end]):
        m = re.match(r"^\s*CHAPTER\s+(" + ROMAN + r")\s*$", l)
        if m:
            chapters.append({"label": m.group(1), "line": i + 1})

    # Sub-chapter headings like "D.-Special provisions..." / "A. Incomes ..."
    # Record (chapter, letter). Before the first chapter heading use "".
    chapter_at_line = {}
    cur_ch = ""
    ch_iter = iter(chapters)
    next_ch = next(ch_iter, None)
    subchapters = []
    for i in range(end):
        if next_ch is not None and i + 1 == next_ch["line"]:
            cur_ch = next_ch["label"]
            next_ch = next(ch_iter, None)
        chapter_at_line[i] = cur_ch
        m = re.match(r"^\s*([A-Z])\.\s*(?:[-\u2013\u2014]|\s)\s*[A-Z]", lines[i])
        if m and cur_ch:
            subchapters.append(
                {"label": f"{cur_ch}-{m.group(1)}", "line": i + 1}
            )

    # Section start candidate scoring.
    def section_candidates(n: int) -> list[int]:
        pat = re.compile(r"^\s{0,2}" + str(n) + r"\.\s")
        hits = [i for i in range(end) if pat.match(lines[i])]
        if n == 207:
            # The official compilation PDF extraction merges the page digit "5"
            # before section 207, producing "5207. (1) ...".
            hits = [i for i in range(end) if re.match(r"^\s*5207\.\s", lines[i])]
        return hits

    def candidate_score(n: int, i: int) -> int:
        l = lines[i]
        rem = re.sub(r"^\s*(?:5?)" + str(n) + r"\.\s*", "", l)
        s = 0
        if re.match(r"^\(?\s*1\s*\)", rem):
            s += 100
        p = prev_nonempty(lines, i)
        if (
            re.search(r"[A-Za-z]", p)
            and p.endswith((".", ")", "?"))
            and " A B " not in p
            and not p.startswith(("A B", "A B C"))
        ):
            s += 30
        if re.search(r"Substituted|Omitted|Inserted|Insertion|Amendment|Finance Act", l):
            s -= 200
        if l.rstrip().endswith((";", ",")):
            s -= 100
        if p.startswith("A B"):
            s -= 100
        if re.search(r"(Substituted|Omitted|Inserted).*Finance Act", p):
            s -= 200
        return s

    sections = []
    missing = []
    chosen: dict[int, int] = {}
    for n in range(1, MAX_SECTION + 1):
        hits = section_candidates(n)
        if not hits:
            missing.append(n)
            continue
        best = max(hits, key=lambda i: (candidate_score(n, i), -i))
        chosen[n] = best

    # Assign line ranges.
    ordered = sorted(chosen.items(), key=lambda kv: kv[1])
    for idx, (n, start) in enumerate(ordered):
        stop = ordered[idx + 1][1] if idx + 1 < len(ordered) else end
        p = prev_nonempty(lines, start)
        title = p if p else ""
        sections.append(
            {
                "number": n,
                "line": start + 1,
                "end_line": stop,
                "chapter": chapter_at_line.get(start, ""),
                "title": title,
                "source_note": (
                    "extracted line begins '5207.' due to page-digit merge; treated as s.207"
                    if n == 207
                    else ""
                ),
            }
        )

    # Schedules in Act 2025.
    schedules = []
    for i, l in enumerate(lines):
        m = re.match(r"^\s*SCHEDULE\s+(" + ROMAN + r")\s*$", l)
        if m:
            schedules.append({"label": m.group(1), "line": i + 1})
    for idx, sch in enumerate(schedules):
        stop = schedules[idx + 1]["line"] - 1 if idx + 1 < len(schedules) else len(lines)
        sch["end_line"] = stop

    return {
        "end_line": end + 1,
        "chapters": chapters,
        "subchapters": subchapters,
        "sections": sections,
        "missing_section_numbers": missing,
        "schedules": schedules,
    }


# ---------------------------------------------------------------------------
# Reference extraction (heuristic)
# ---------------------------------------------------------------------------

SECTION_REF_START = re.compile(r"(?<![-\w])sections?\s+(?=\d)", re.IGNORECASE)
TOKEN = re.compile(r"\s*(\d{1,3})[A-Z]?(?:\s*\([^)]*\))*")
NUM = re.compile(r"\s*(\d{1,3})[A-Z]?(?:\s*\([^)]*\))*")


def parse_number_list(text: str, start: int) -> list[tuple[int, int]]:
    """Parse a list/ranges of section numbers after the word 'section(s)'.
    Returns list of (number, index-of-number-in-text)."""
    out: list[tuple[int, int]] = []
    pos = start
    while True:
        m = TOKEN.match(text, pos)
        if not m:
            break
        a = int(m.group(1))
        a_idx = m.start(1)
        out.append((a, a_idx))
        pos = m.end()
        # Look for a range connector.
        rest = text[pos:]
        rm = re.match(r"\s*(to|[-–—])\s+", rest)
        if rm:
            p2 = pos + rm.end()
            m2 = TOKEN.match(text, p2)
            if m2:
                b = int(m2.group(1))
                b_idx = m2.start(1)
                if a < b and b - a <= 80 and b <= 600:
                    for k in range(a + 1, b + 1):
                        out.append((k, b_idx))
                    pos = m2.end()
                    # after range, allow list continuation
                else:
                    out.append((b, b_idx))
                    pos = m2.end()
            else:
                break
        # List continuation: comma / and / or.
        rest = text[pos:]
        cm = re.match(r"\s*(?:,|;|\band\b|\bor\b)\s*", rest, re.IGNORECASE)
        if not cm:
            break
        p2 = pos + cm.end()
        # Only continue if a number token starts right here.
        if not re.match(r"\d", text[p2 : p2 + 1]):
            break
        pos = p2
    # Some lists use commas and numbers; dedupe preserving order.
    seen = set()
    dedup = []
    for n, idx in out:
        if n not in seen:
            seen.add(n)
            dedup.append((n, idx))
    return dedup


def context_for(text: str, pos: int, width: int = 320) -> str:
    return text[max(0, pos - width) : pos + width]


OLD_LAW_RE = re.compile(
    r"Income[-\s]*tax Act,\s*1961|1961 Act|repealed Income[-\s]*tax Act|repealed Act",
    re.IGNORECASE,
)


def looks_like_old_1961_context(ctx: str) -> bool:
    return bool(OLD_LAW_RE.search(ctx))


def extract_refs(text: str) -> list[dict]:
    refs = []
    for m in SECTION_REF_START.finditer(text):
        nums = parse_number_list(text, m.end())
        for n, idx in nums:
            abs_pos = m.start() + idx
            ctx = context_for(text, abs_pos)
            refs.append(
                {
                    "target": n,
                    "pos": abs_pos,
                    "raw": text[abs_pos : abs_pos + 12].split("\n")[0],
                    "old_1961_context": looks_like_old_1961_context(ctx),
                }
            )
    return refs


def extract_schedule_refs(text: str) -> list[dict]:
    out = []
    for m in re.finditer(r"\bSchedule\s+(" + ROMAN + r")\b", text):
        out.append({"target": m.group(1), "pos": m.start(), "raw": m.group(0)})
    return out


def extract_chapter_refs(text: str) -> list[dict]:
    out = []
    for m in re.finditer(r"\bChapter\s+(" + ROMAN + r"(?:-[A-Z])?)\b", text):
        out.append({"target": m.group(1), "pos": m.start(), "raw": m.group(0)})
    return out


# ---------------------------------------------------------------------------
# Finance Act 2026 parsing
# ---------------------------------------------------------------------------

def parse_finance_act(lines: list[str]) -> dict:
    start = next(
        i
        for i, l in enumerate(lines)
        if l.strip().startswith("B.") and "Income-tax under the Income-tax Act, 2025" in l
    )
    end = next(i for i, l in enumerate(lines) if l.strip() == "CHAPTER IV" and i > start)

    amendments = []
    pos = start
    for n in range(35, 130):
        pat = re.compile(r"^\s{0,2}" + str(n) + r"\.\s")
        hits = [i for i in range(pos, end) if pat.match(lines[i])]
        if not hits:
            amendments.append({"fa_section": n, "line": None, "error": "not found"})
            continue
        i = hits[0]
        pos = i + 1
        j = i
        parts = []
        while j < end and len(parts) < 6:
            if lines[j].strip():
                parts.append(lines[j].strip())
            j += 1
        head = " ".join(parts)
        target = parse_fa_target(head)
        target["fa_section"] = n
        target["line"] = i + 1
        target["head"] = head[:300]
        amendments.append(target)
    return {
        "part_start_line": start + 1,
        "part_end_line": end + 1,
        "amendments": amendments,
    }


def parse_fa_target(head: str) -> dict:
    h = head.replace(" -", "-").replace("- ", "-")
    # Remove leading FA section number.
    h = re.sub(r"^\d+\.\s*", "", h)
    rec = {"kind": "unknown", "targets": [], "operation": "unknown"}
    if re.search(r"\b(Substituted|Substitution)\b", h, re.I):
        rec["operation"] = "substitution"
    elif re.search(r"\b(Omitted|Omission)\b", h, re.I):
        rec["operation"] = "omission"
    elif re.search(r"\b(Inserted|Insertion)\b", h, re.I):
        rec["operation"] = "insertion"
    elif re.search(r"\b(In section|In Schedule|Amendment of)\b", h, re.I):
        rec["operation"] = "amendment"

    ms = re.search(r"\b(?:In|For|After|Section)\s+sections?\s+([0-9][0-9A-Za-z,\s]*(?:and\s+\d+[A-Za-z]?)?)", h, re.I)
    if ms:
        rec["kind"] = "section"
        chunk = ms.group(1)
        # Stop at non-list words after the first number/letter etc.
        nums = re.findall(r"\b(\d{1,3}[A-Z]?)\b", chunk.split(" of ")[0].split(" to ")[0])
        rec["targets"] = nums[:4]
    msch = re.search(r"\bIn\s+Schedule\s+(" + ROMAN + r")\b", h, re.I)
    if msch:
        rec["kind"] = "schedule"
        rec["targets"] = [msch.group(1).upper()]
    return rec


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> int:
    act_lines = read_lines(ACT_TXT)
    act = parse_act(act_lines)

    # Section-level references (body, including compilation footnotes at first pass).
    sec_by_num = {s["number"]: s for s in act["sections"]}
    edges = []
    dangling = []
    old_act_refs = 0
    for s in act["sections"]:
        chunk = "\n".join(act_lines[s["line"] - 1 : s["end_line"]])
        # Ignore self-line's section number etc.; only explicit 'section(s) N'.
        refs = extract_refs(chunk)
        out_targets = set()
        for r in refs:
            t = r["target"]
            if r["old_1961_context"]:
                old_act_refs += 1
                continue
            if 1 <= t <= MAX_SECTION and t in sec_by_num:
                if t != s["number"]:
                    out_targets.add(t)
                edges.append(
                    {
                        "from": s["number"],
                        "to": t,
                        "line": s["line"] + chunk[: r["pos"]].count("\n"),
                    }
                )
            else:
                dangling.append(
                    {
                        "from": s["number"],
                        "to": t,
                        "line": s["line"] + chunk[: r["pos"]].count("\n"),
                        "context": chunk[max(0, r["pos"] - 80) : r["pos"] + 80].replace("\n", " "),
                    }
                )
        s["refs_out"] = sorted(out_targets)
        s["refs_out_count"] = len(out_targets)

    valid_labels = {s["label"] for s in act["schedules"]}
    schedule_refs = []
    schedule_dangling = []
    for sch in act["schedules"]:
        chunk = "\n".join(act_lines[sch["line"] - 1 : sch["end_line"]])
        for r in extract_schedule_refs(chunk):
            rec = {"from_schedule": sch["label"], "to": r["target"], "line": sch["line"] + chunk[: r["pos"]].count("\n")}
            schedule_refs.append(rec)
            if r["target"] not in valid_labels:
                schedule_dangling.append(rec)

    # Body schedule references (from section chunks).
    body_schedule_refs = []
    for s in act["sections"]:
        chunk = "\n".join(act_lines[s["line"] - 1 : s["end_line"]])
        for r in extract_schedule_refs(chunk):
            body_schedule_refs.append(
                {"from_section": s["number"], "to": r["target"], "line": s["line"] + chunk[: r["pos"]].count("\n")}
            )

    # Chapter references: valid = main chapters + detected subchapters.
    valid_chapters = {c["label"] for c in act["chapters"]} | {c["label"] for c in act["subchapters"]}
    chapter_refs = Counter()
    chapter_refs_invalid = Counter()
    for s in act["sections"]:
        chunk = "\n".join(act_lines[s["line"] - 1 : s["end_line"]])
        for r in extract_chapter_refs(chunk):
            chapter_refs[r["target"]] += 1
            if r["target"] not in valid_chapters:
                chapter_refs_invalid[r["target"]] += 1

    # Reverse graph and stats.
    inbound = Counter()
    for e in edges:
        inbound[e["to"]] += 1
    unique_edges = len({(e["from"], e["to"]) for e in edges})
    self_refs = [e for e in edges if e["from"] == e["to"]]

    # Finance Act 2026 amendments and target validation.
    fa = parse_finance_act(read_lines(FA_TXT))
    fa_missing_targets = []
    for a in fa["amendments"]:
        for t in a.get("targets", []):
            if a.get("kind") == "section":
                base = re.sub(r"[A-Z]+$", "", t)
                if not re.fullmatch(r"\d+", base):
                    fa_missing_targets.append({"fa_section": a["fa_section"], "target": t, "reason": "could not parse numeric target"})
                elif int(base) > MAX_SECTION:
                    fa_missing_targets.append({"fa_section": a["fa_section"], "target": t, "reason": "numeric target > 536"})
            elif a.get("kind") == "schedule":
                if t not in valid_labels:
                    fa_missing_targets.append({"fa_section": a["fa_section"], "target": t, "reason": "unknown schedule"})

    # Sanity checks.
    checks = {
        "section_count": len(act["sections"]),
        "missing_section_numbers": act["missing_section_numbers"],
        "unique_reference_edges": unique_edges,
        "total_reference_occurrences": len(edges),
        "self_references": len(self_refs),
        "old_1961_context_refs_skipped": old_act_refs,
        "dangling_section_refs": dangling,
        "inbound_zero_sections": sorted(
            n for n in sec_by_num if inbound.get(n, 0) == 0 and n not in (1,)
        ),
        "most_referenced_sections": [
            {"section": n, "inbound_edges": c}
            for n, c in inbound.most_common(15)
        ],
        "schedule_refs_from_schedules": len(schedule_refs),
        "schedule_refs_dangling": schedule_dangling,
        "schedule_refs_from_sections": len(body_schedule_refs),
        "schedule_refs_from_sections_dangling": sorted(
            {r["to"] for r in body_schedule_refs if r["to"] not in valid_labels}
        ),
        "chapter_refs_invalid": [{"chapter": k, "count": v} for k, v in chapter_refs_invalid.most_common()],
    }

    output = {
        "sources": {
            "act": "statutes/act-2025-as-amended-by-fa-2026.txt",
            "finance_act": "statutes/finance-act-2026-gazette.txt",
        },
        "notes": [
            "Heuristic structural extraction only; not legal interpretation and not tax advice.",
            "References in reproduced prior-law footnotes may remain as candidate edges; spot-check before relying on a count.",
            "Section 207 line in the consolidated extraction begins '5207.' (page digit merged); normalized to section 207.",
        ],
        "act": act,
        "finance_act_2026": fa,
        "schedule_refs": schedule_refs + body_schedule_refs,
        "chapter_refs": dict(chapter_refs.most_common()),
        "checks": checks,
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_MD.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(output, ensure_ascii=False, indent=1), encoding="utf-8")

    # Markdown report
    lines = []
    a = lines.append
    a("# Whole-Act structural audit — Income-tax Act, 2025 + Finance Act, 2026")
    a("")
    a("**Generated by:** `tools/act_struct.py` (heuristic extraction prototype).")
    a("")
    a("**Status:** structural scan of the consolidated Act text and the enacted Finance Act 2026 gazette extraction. This is an audit aid, not a legal interpretation and **not tax advice**.")
    a("")
    a("## 1. Coverage")
    a("")
    a(f"- Act sections parsed: **{len(act['sections'])}** (expected 1–{MAX_SECTION}); missing: {act['missing_section_numbers'] or 'none'}.")
    a(f"- Chapters detected: **{len(act['chapters'])}** main chapters; sub-chapter labels: **{len(act['subchapters'])}**.")
    a(f"- Schedules detected: **{len(act['schedules'])}** ({', '.join('Schedule ' + s['label'] for s in act['schedules'])}).")
    a(f"- Finance Act 2026 Part B (Act 2025 amendments): sections **35–129**, with **{len([x for x in fa['amendments'] if x.get('line')])}** amendment clauses located.")
    a("")
    a("## 2. Section cross-reference graph (prototype counts)")
    a("")
    a(f"- Distinct section-to-section edges: **{unique_edges}** ({len(edges)} occurrences).")
    a(f"- References skipped because nearby context cites the 1961 Act/repealed Act: {old_act_refs}.")
    a(f"- Candidate unresolved section references: **{len(dangling)}** occurrence(s).")
    a(f"- Sections with no inbound section reference in this heuristic pass: **{len(checks['inbound_zero_sections'])}** (section 1 excluded).")
    a("")
    a("### Most referenced sections (inbound edges)")
    a("")
    a("| Section | Inbound edges |")
    a("|---|---:|")
    for x in checks["most_referenced_sections"]:
        a(f"| {x['section']} | {x['inbound_edges']} |")
    a("")
    a("### Schedule / Chapter references")
    a("")
    a(f"- Schedule references from schedules: {len(schedule_refs)}; candidate unresolved: {len(schedule_dangling)}.")
    a(f"- Schedule references from sections: {len(body_schedule_refs)}; candidate unresolved: {checks['schedule_refs_from_sections_dangling'] or 'none'}.")
    a(f"- Chapter references not matching a detected chapter/sub-chapter heading (usually references to the 1961 Act or another Act, but verify): {', '.join(c['chapter'] for c in checks['chapter_refs_invalid']) or 'none'}.")
    a("")
    a("### Candidate unresolved section references (first 40)")
    a("")
    if dangling:
        a("| From s. | Target | Line | Context |")
        a("|---:|---:|---:|---|")
        for d in dangling[:40]:
            ctx = d["context"].replace("|", "/")[:110]
            a(f"| {d['from']} | {d['to']} | {d['line']} | {ctx} |")
        if len(dangling) > 40:
            a(f"\n_({len(dangling) - 40} more in JSON.)_")
    else:
        a("None under this heuristic pass.")
    a("")
    a("## 3. Finance Act 2026 amendment targets (Act 2025)")
    a("")
    a("| FA s. | Kind | Targets | Operation |")
    a("|---:|---|---|---|")
    for x in fa["amendments"]:
        if x.get("line") is None:
            a(f"| {x['fa_section']} | MISSING | | |")
        else:
            a(f"| {x['fa_section']} | {x.get('kind','')} | {', '.join(x.get('targets', []))} | {x.get('operation','')} |")
    a("")
    a("## 4. Extraction caveats")
    a("")
    a("- The consolidated Act text includes reproduced prior-law footnotes; references inside those footnotes can leak into graph counts until a footnote-aware parser is added.")
    a("- Superscript footnote markers can merge into section numbers in the PDF extraction (e.g. `section 6717` for section 67 with footnote 17; several such 4+ digit sequences exist). The current parser counts only the first digits and must be hardened before trusting graph counts.")
    a("- Section 207 in the consolidated extraction starts with `5207.` because page digit `5` merged with the number; the extractor normalizes this and records it as an extraction artifact, not an Act error.")
    a("- Old Act (Income-tax Act, 1961) references are filtered only by nearby context words; some may remain or be skipped.")
    a("- Nothing here is proved in Lean yet; this prototype defines the data that the structural Lean layer will later encode and check.")
    a("")
    a("## 5. Next steps")
    a("")
    a("- Tune footnote-aware reference extraction and review all unresolved references manually.")
    a("- Generate the Lean structural module (section IDs, schedule IDs, amendment records, edge list) from `data/act_structure.json`.")
    a("- Add consistency checks that Lean itself proves (all section IDs in range, every edge target present, no malformed amendment target).")
    a("- Build the static public status site from the JSON.")
    a("")
    OUT_MD.write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(f"Wrote {OUT_JSON.relative_to(ROOT)}")
    print(f"Wrote {OUT_MD.relative_to(ROOT)}")
    print(f"sections={len(act['sections'])} schedules={len(act['schedules'])} edges={unique_edges} occurrences={len(edges)} dangling={len(dangling)} old_skipped={old_act_refs}")
    print("fa amendments:", len(fa["amendments"]), "missing:", fa_missing_targets[:10])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
