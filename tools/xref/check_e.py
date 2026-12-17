"""Check (e): plain-text references (linked or not) resolved against the provision tree.
Usage: python3 check_e.py <act.json> <provisions.json> <out.csv>
Covers: "section N(x)(y)", "sub-section (2)", "clause (b) of sub-section (2)", "sub-clause (ii)",
"item (A)", plurals/lists/ranges, "Schedule IV", "Chapter XVII-B", "paragraph 2(2) of Schedule XV".
References followed by "of the <other> Act" are skipped.
"""
import json, re, sys, csv, collections

items = json.load(open(sys.argv[1]))['items']
P = json.load(open(sys.argv[2]))
ids = {p['id'].split('#')[0] for p in P}
omitted = {p['id'] for p in P if p.get('omitted')}
parent = {p['id']: p['parent'] for p in P}
sections = {p['id'] for p in P if p['kind'] == 'root'}
chapters = set()
from bs4 import BeautifulSoup as _BS
_cur = None
for i in items:
    ch = re.sub(r'^CHAPTER\s+', '', str(i['fields'].get('chapterNumber') or '').strip().upper())
    if not ch or ch == 'SCHEDULE': continue
    chapters.add(ch)
    head = _BS((i['fields'].get('documentContent') or '')[:6000], 'lxml').get_text(' ')
    for pl in re.findall(r'\b([A-Z])\s*\.\s*[—–-]{1,2}\s*[A-Z]', head):
        chapters.add(f'{ch}-{pl}')

def norm(t):
    t = re.sub(r'\(\s*([^()\s]+)\s*\)', r'(\1)', t)
    return re.sub(r'\s+', ' ', t)

L = r'\(([0-9]+[A-Z]*|[a-z]{1,5}|[A-Z]{1,5})\)'
LIST = r'(' + L + r'(?:\s*(?:,|and|or|to|,\s*and|,\s*or)\s*' + L + r')*)'
UNIT = r'(sub-sections?|clauses?|sub-clauses?|items?|sub-items?|paragraphs?|sub-paragraphs?)'
def other_act(after):
    seg = re.split(r'[;:—]|\.\s', after, maxsplit=1)[0][:220]
    if re.search(r'\bthis Act\b', seg) and not re.search(r'\b(?:said|repealed)\s+(?:Income-tax\s+)?Act|Act,\s*1961', seg):
        return False
    return bool(re.search(r"\b(?:of|under|in)\s+the\s+(?:said\s+Act|repealed\b|(?!Income-tax Act, 2025)(?:[\w'’()\-]+,?\s+){0,25}?(?:Act|Code|Sanhita|Constitution|Rules|Regulations?|regulation|Scheme)\b)", seg)) \
        or bool(re.search(r'\bof\s+(?:sub-)?regulation\b|\bof\s+Note\b|\bof\s+that\b|\bthereof\b|\bof\s+the\s+said\b', seg[:40]))
OTHER_ACT = re.compile(r'^\s*(?:,\s*)?(?:of|under|in)\s+(?:the\s+)?(?!Income-tax Act, 2025)([A-Z][\w\-,() ]{0,80}?Act|Constitution|Code|Rules|Regulations)\b')

def labels(lst):
    out = []
    parts = re.findall(r'(to)?\s*' + L, lst)
    for to, l in parts:
        out.append(('to' if to else '', l))
    return out

def expand(lst):
    """'(a), (b) and (d)' -> [a,b,d]; '(a) to (d)' -> endpoints only (range checked at ends)."""
    return [l for _, l in labels(lst)]

def up(node):
    while node:
        yield node
        node = parent.get(node)

def resolve_rel(node, chain):
    """chain: labels from outermost to innermost, relative to some ancestor of node."""
    for a in up(node):
        cand = a + ''.join(f'({l})' for l in chain)
        if cand in ids:
            return cand
    return None

rows, stat = [], collections.Counter()

EDGES = []
def flag(p, ref, path, res, ctx):
    stat[res] += 1
    EDGES.append(dict(src=p['id'], tgt=path or '', res=res, ref=ref))
    if res != 'ok':
        rows.append(dict(source=p['id'], item=p['item'], ref=ref, path=path or '', result=res, context=ctx))

SEC_REF = re.compile(r'\b(sections?)\s+([0-9]+[A-Z]*)(?P<chain>(?:' + L + r')*)(?P<alts>(?:\s*(?:,|and|or|to|,\s*and|,\s*or)\s*(?:' + L + r')+)*)')
REL_REF = re.compile(UNIT + r'\s+' + LIST + r'((?:\s*(?:,\s*)?of\s+(?:the\s+said\s+|the\s+)?' + UNIT + r'\s+' + L + r')*)')

for p in P:
    if p['kind'] in ('table',):
        continue
    t = norm(p['text'])
    sec = p['item'].split(None, 1)
    base = sec[1] if sec[0] == 'Section' else 'Sch' + sec[1]
    used = []
    # 1. explicit "section N(x)(y)" (+ "or (z)" alternatives)
    for m in SEC_REF.finditer(t):
        after = t[m.end():m.end() + 260]
        if other_act(after):
            stat['skip_other_act'] += 1; continue
        n, chain = m.group(2), re.findall(L, m.group('chain') or '')
        if n not in sections:
            flag(p, m.group(0), n, 'NO_SUCH_SECTION', t[max(0, m.start()-60):m.end()+40]); continue
        # prefix "clause (b) of section N(1)"
        pre = re.search(r'((?:' + UNIT + r'\s+' + L + r'\s+of\s+(?:the\s+)?)+)$', t[:m.start()])
        prechain = []
        if pre:
            prechain = [x[1] for x in re.findall(UNIT + r'\s+' + L, pre.group(1))][::-1]
            used.append(pre.span())
        full = chain + prechain
        path = n + ''.join(f'({l})' for l in full)
        res = 'ok' if (not full or path in ids) else 'MISSING'
        if path in omitted: res = 'OMITTED_TARGET'
        flag(p, m.group(0), path, res, t[max(0, m.start()-60):m.end()+40])
        used.append(m.span())
        if chain:
            def typ(l): return 'd' if l[0].isdigit() else ('u' if l.isupper() else 'l')
            for alt in re.findall(r'((?:' + L + r')+)', m.group('alts') or ''):
                a_ch = re.findall(L, alt[0] if isinstance(alt, tuple) else alt); a = a_ch[0]
                k = max((i for i, l in enumerate(chain) if typ(l) == typ(a)), default=len(chain)-1)
                ap = n + ''.join(f'({l})' for l in chain[:k] + a_ch + prechain)
                r2 = 'ok' if ap in ids else ('OMITTED_TARGET' if ap in omitted else 'MISSING')
                flag(p, m.group(0), ap, r2, t[max(0, m.start()-60):m.end()+40])
    # 2. relative "sub-section (2)", "clause (b) of sub-section (2)", lists
    for m in REL_REF.finditer(t):
        if any(a <= m.start() < b for a, b in used):
            continue
        after = t[m.end():m.end() + 260]
        if re.match(r'\s*(?:,\s*)?of\s+(?:the\s+)?(?:said\s+|that\s+)?(?:section|sections|Schedule|sub-section)\b', after):
            continue       # handled by SEC_REF prefix or schedule ref
        if other_act(after):
            stat['skip_other_act'] += 1; continue
        unit, lst, outer = m.group(1), m.group(2), m.group(m.lastindex - 2) if False else None
        outer_chain = [x[1] for x in re.findall(UNIT + r'\s+' + L, t[m.start() + len(m.group(1)) + 1 + len(m.group(2)):m.end()])][::-1]
        if unit.startswith(('paragraph', 'sub-paragraph')) and not base.startswith('Sch'):
            continue
        for l in expand(lst):
            if unit.startswith('paragraph'):
                path = f'{base}/{l}'; got = path if path in ids else None
            elif unit.startswith('sub-paragraph'):
                got = resolve_rel(p['id'], [l])
                path = f'{p["id"]}~({l})'
            elif outer_chain:
                got = resolve_rel(p['id'], outer_chain + [l]); path = '~' + ''.join(f'({x})' for x in outer_chain + [l])
            elif unit.startswith('sub-section'):
                path = f'{base}({l})'; got = path if path in ids else resolve_rel(p['id'], [l])
            else:
                ms = re.search(r'\bin\s+section\s+([0-9]+[A-Z]*)\s*,\s*$', t[:m.start()])
                if ms:
                    path = f'{ms.group(1)}({l})'; got = path if path in ids else None
                else:
                    got = resolve_rel(p['id'], [l]); path = f'~({l})'
            res = 'ok' if got else 'UNRESOLVED'
            if got and got in omitted: res = 'OMITTED_TARGET'
            flag(p, m.group(0), got or path, res, t[max(0, m.start()-60):m.end()+40])
    # 3. Schedules and Chapters
    for m in re.finditer(r'\bSchedules?\s+((?:[IVXL]+\b\s*(?:,|and|or|to)?\s*)+)', t):
        for r in re.findall(r'[IVXL]+', m.group(1)):
            res = 'ok' if 'Sch' + r in sections else 'NO_SUCH_SCHEDULE'
            if other_act(t[m.end():m.end()+220]): continue
            flag(p, m.group(0), 'Sch' + r, res, t[max(0, m.start()-60):m.end()+40])
    for m in re.finditer(r'\bChapter\s+([IVXL]+(?:-[A-Z])?)\b', t):
        if other_act(t[m.end():m.end()+220]): continue
        res = 'ok' if m.group(1).upper() in chapters else 'NO_SUCH_CHAPTER'
        flag(p, m.group(0), m.group(1), res, t[max(0, m.start()-60):m.end()+40])

with open(sys.argv[3], 'w', newline='', encoding='utf-8') as f:
    w = csv.DictWriter(f, fieldnames=['source', 'item', 'ref', 'path', 'result', 'context'])
    w.writeheader(); w.writerows(rows)
print(dict(stat))
json.dump(EDGES, open(sys.argv[3].replace('.csv', '_edges.json'), 'w'), ensure_ascii=False)
