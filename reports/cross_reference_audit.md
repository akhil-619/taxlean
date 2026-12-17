# Cross-reference audit: Income-tax Act, 2025 (as amended by Finance Act, 2026)

Generated 2026-12-17. Machine checks plus a Lean proof. **Not tax advice; not a legal opinion.**

## Source

The official consolidated text published by the Income Tax Department (incometaxindia.gov.in, "Income-tax Act, 2025", year 2026): 553 items = sections 1–536, inserted s.354A and Schedules I–XVI, as HTML with the site's own hyperlinks and footnotes. See `SOURCES.md` §5 for how it was obtained and checked. The text itself is not redistributed here.

## What was checked

| Check | What it asks | Result |
|---|---|---|
| (a) Link target exists | Does every hyperlink point to a real section/schedule? | 2,497 links (95 inside footnotes excluded): **0 broken** |
| (b) Link matches its words | Does "section 515(3)(b)" link to section 515? | **0 mismatches** (11 list-style link texts in s.11 checked by their labels) |
| (c) Clause-level target exists | Does 515**(3)(b)** exist inside s.515? | 1,268 clause-level link targets: all exist except F1–F3 |
| (d) Omitted provisions | Does anything still cite a provision that FA 2026 omitted? | 11 omitted provisions; **0 live references** (only in footnotes, which keep old wording) |
| (e) Plain-text references | "sub-section (2)", "clause (b) of sub-section (1)", "section 70(1)(zd)" etc., linked or not | 3,742 resolved; 407 skipped as references to other Acts; F1–F3 + 7 parser gaps |

The Act was broken into a provision tree of **8,191 provisions** (sub-sections, clauses, sub-clauses, items, notes, schedule paragraphs): `data/provisions.json`.

## Lean proof

`TaxLean/Act/Resolve.lean`, checked by the Lean kernel (`decide +kernel`), audited by `tools/audit.sh`:

- `every_reference_resolves`: each of the 3,742 resolved references points to a provision that exists in the section or schedule it names.
- `known_broken_are_broken`: the references in F1–F3 point to provisions that do **not** exist.
- `intended_targets_exist`: 32(h), 70(1)(zd), 70(1)(ze), 70(1)(zf) do exist.
- `parserGaps` lists, by name, the 7 references the parser could not resolve (87(1), 88(1), 511(10) closing words; two references to other Acts that the filter missed). They are excluded from the theorem, not hidden.

What the proof does **not** cover: whether the parser read the text correctly. That is why each finding below was also checked against the gazette.

## Findings

| # | Where | Reference as written | Problem | Gazette (No. 35, 21 Aug 2025) |
|---|---|---|---|---|
| F1 | s.36(9) | "section 32(1)(h)" | s.32 has no sub-sections; the clause is **32(h)** | p. 63 |
| F2 | s.71(2) | "section 70(zd) or (zf)" | s.70 has sub-sections; elsewhere the Act writes **70(1)(zd)** | p. 117 |
| F3 | s.71(3) | "section 70(ze)" | same as F2; should be **70(1)(ze)** | p. 117 |
| F4 | Schedule II, Sl. No. 17 | "section 10(15)(iii) … of the Income-tax Act, 1961" | Text is correct; the **website** hyperlinks it to s.10 of the 2025 Act | p. 502 |

F1–F3 are in the Act as enacted, not introduced by the consolidation. In each case the intended provision is clear from context, so the practical effect is likely nil; they are citation slips, the kind usually fixed in a later Finance Act. F4 is a website linking error only.

Details: `reports/findings.csv`. Parser false alarms: `reports/triage_artefacts.csv`. Per-link results: `reports/clause_level_link_checks.csv`.

## Caveats

- Structural check only: it says nothing about what any provision means.
- The website's consolidation is the source; the gazette was used to confirm the findings, not to re-derive the whole tree.
- Chapter references (103, e.g. "Chapter XIX-B") are not in the Lean proof.
- References to other Acts were filtered by wording ("of the Income-tax Act, 1961", "of the … Act"); a misfiltered reference could hide an error.
