"""Check every reference to a table row ("Table: Sl. No. X(y)") in the
Income-tax Act, 2025 against the rows that actually exist. Footnote text is excluded."""
import json, re, csv, sys, html as H
from bs4 import BeautifulSoup
SRC = sys.argv[1]; OUT = sys.argv[2]
d = json.load(open(SRC))
ROM = r'(?:i|ii|iii|iv|v|vi|vii|viii|ix|x|xi|xii|xiii|xiv|xv|xvi|xvii|xviii|xix|xx)'
def clean(s): return re.sub(r'\s+', ' ', H.unescape(s)).strip()
def key(title):
    t = title.split()
    return ('s', t[1].upper()) if t[0] == 'Section' else ('sch', t[1].upper())

# ---- 1. row index: item -> list of tables, each {main: set(sub)}
index = {}
texts = {}
for it in d['items']:
    s = BeautifulSoup(it['fields']['documentContent'], 'lxml')
    for f in s.select('.footprint'): f.decompose()
    for st in s.find_all('style'): st.decompose()
    for a in s.find_all('a', href=re.compile('ShowFootnote')): a.decompose()   # footnote markers
    for sup in s.find_all('sup'): sup.decompose()
    texts[key(it['title'])] = clean(s.get_text(' '))
    tabs = []
    marks = []
    for t in s.find_all('table'):
        body = t.find('tbody', recursive=False) or t
        rows = body.find_all('tr', recursive=False)
        if not rows or 'Sl. No' not in rows[0].get_text() or t.find_parent('table'): continue
        t.insert_before(f' @@T{len(marks)}@@ '); marks.append(t)
    full = clean(s.get_text(' '))
    for ti, t in enumerate(marks):
        body = t.find('tbody', recursive=False) or t
        rows = body.find_all('tr', recursive=False)
        before = full[:full.find(f'@@T{ti}@@')]
        subs = re.findall(r'(?:^|[.:\u2014;] )\(\s*(\d+)\s*\) [A-Z]', before)
        subsec = subs[-1] if subs else None
        rowsd = {}; cur = None
        for r in rows[1:]:
            cells = r.find_all('td', recursive=False)
            if not cells: continue
            c0 = clean(cells[0].get_text(' ')).lstrip('[ ')
            m = re.match(r'^(\d+)\s*([A-Z])?\s*\.\s*(.*)$', c0) or re.match(r'^(\d+)\s*([A-Z])?\s*()$', c0)
            if m:
                cur = m.group(1) + (m.group(2) or ''); rowsd.setdefault(cur, set())
                rest = m.group(3) + ' ' + ' '.join(clean(c.get_text(' ')) for c in cells[1:2])
            else:
                rest = ' '.join(clean(c.get_text(' ')) for c in cells[:2])
            if cur:
                for sm in re.finditer(r'(?:^|\s)\(\s*(' + ROM + r')\s*\)', rest[:12]):
                    rowsd[cur].add(sm.group(1))
                # nested sub-items inside the same cell
                for sm in re.finditer(r'\(\s*(' + ROM + r')\s*\)\s+[A-Z]', rest):
                    rowsd[cur].add(sm.group(1))
        if rowsd: tabs.append((subsec, rowsd))
    if tabs: index[key(it['title'])] = tabs
    texts[key(it['title'])] = re.sub(r' @@T\d+@@ ', ' ', texts[key(it['title'])])

# ---- 2. references
def expand(spec):
    """'33 to 40' / '3 and 4' / '8( v )' / '20 or 21' -> list of (main, sub|None)"""
    out = []
    spec = re.sub(r'\s+', ' ', spec)
    for part in re.split(r',|\band\b|\bor\b', spec):
        part = part.strip()
        m = re.match(r'^(\d+[A-Z]?)\s*to\s*(\d+[A-Z]?)$', part)
        if m and m.group(1).isdigit() and m.group(2).isdigit():
            out += [(str(n), None) for n in range(int(m.group(1)), int(m.group(2)) + 1)]; continue
        m = re.match(r'^(\d+[A-Z]?)\s*(?:\(\s*(' + ROM + r')\b\s*\)?)?', part)
        if m: out.append((m.group(1), m.group(2)))
    return out

REF = re.compile(r'(?:(sections?\s+|\bor\s+|,\s*|\band\s+)(\d+[A-Z]?)\s*(?:\(\s*(\d+)\s*\))?|(Schedule)\s+([IVX]+)|(sub-section)\s*\(\s*\d+\s*\)|(this section))?'
                 r'\s*[\(\[]\s*Table\s*:?\s*Sl\.\s*Nos?\.\s*([0-9A-Za-z\(\)\s,]+?(?:to\s*\d+)?)\s*[\)\]]')
sources = dict(texts)
if len(sys.argv) > 3:
    for it in json.load(open(sys.argv[3]))['items']:
        h = it['fields'].get('documentContent') or ''
        h = re.sub(r'(?is)<style.*?</style>', '', h); i = h.find('class="footprint" id="fn')
        if i > 0: h = h[:h.rfind('<', 0, i)]
        sources[('rules', it['title'])] = clean(re.sub(r'<[^>]+>', ' ', h))
results = []
for k, v in sources.items():
    last_target = None
    for m in REF.finditer(v):
        sub_k = None
        if m.group(1): tgt = ('s', m.group(2).upper()); sub_k = m.group(3)
        elif m.group(4): tgt = ('sch', m.group(5).upper())
        elif m.group(6) or m.group(7): tgt = k if k[0] != 'rules' else None
        else: tgt = last_target or (k if k[0] != 'rules' else None)          # bare "(Table: Sl. No. 7)" chained to previous target
        last_target = tgt
        spec = m.group(8)
        if tgt is None: continue            # a rule's own table
        alltabs = index.get(tgt)
        tabs = None if alltabs is None else [r for (sk, r) in alltabs if sub_k is None or sk == sub_k]
        if alltabs is not None and not tabs: tabs = []
        for main, sub in expand(spec):
            if tabs is None: status = 'no table in target'
            elif not tabs: status = 'no table in that sub-section'
            elif not any(main in t for t in tabs): status = 'row missing'
            elif sub and not any(sub in t.get(main, ()) for t in tabs): status = 'sub-item missing'
            else: status = 'ok'
            results.append({'in': f'{k[0]} {k[1]}', 'target': f'{tgt[0]} {tgt[1]}' + (f'({sub_k})' if sub_k else ''), 'row': main + (f'({sub})' if sub else ''),
                            'status': status, 'context': v[max(0, m.start() - 90): m.end() + 30]})
with open(OUT, 'w', newline='', encoding='utf-8') as f:
    w = csv.DictWriter(f, fieldnames=list(results[0])); w.writeheader(); w.writerows(results)
from collections import Counter
print('tables indexed in', len(index), 'items;', sum(len(t) for t in index.values()), 'tables')
print('by source:', Counter(r['in'].split()[0] for r in results))
print('row references:', len(results), Counter(r['status'] for r in results))
