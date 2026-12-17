"""Check (c): does the clause-level path of each linked reference exist?
Usage: python3 check_c.py <act.json> <linkctx.json> <provisions.json> <out.csv>
"""
import json, re, sys, csv, collections

items = json.load(open(sys.argv[1]))['items']
L = json.load(open(sys.argv[2]))
P = json.load(open(sys.argv[3]))
ids = {p['id'].split('#')[0] for p in P}
omitted = {p['id'] for p in P if p.get('omitted')}
by_cms = {str(i['fields']['sectionCMSID']).strip(): i for i in items}

def base_of(title):
    k, n = title.split(None, 1)
    return n if k == 'Section' else 'Sch' + n

LAB = r'\(\s*([0-9]+[A-Z]*|[a-z]{1,4}|[A-Z]{1,5})\s*\)'
PRE = re.compile(r'((?:(?:sub-section|clause|sub-clause|item|sub-item)\s*' + LAB + r'\s*(?:,\s*)?(?:of\s+(?:the\s+)?)?)+)$', re.I)
PRE1 = re.compile(r'(sub-section|clause|sub-clause|item|sub-item)\s*' + LAB, re.I)

def parse(x, tbase):
    s = x['text'] + x['after']
    s = re.sub(r'^\s*(sections?|schedules?)\s+', '', s, flags=re.I)
    m = re.match(r'\s*([0-9]+[A-Z]*|[IVXL]+)\b', s)
    if not m:
        return None, []
    rest = s[m.end():]
    labs = []
    while True:
        m2 = re.match(r'\s*' + LAB, rest)
        if not m2 or rest.lstrip().startswith('(Table'):
            break
        labs.append(m2.group(1)); rest = rest[m2.end():]
    alts = []
    if labs:   # "( a ) or ( b )", "(a), (b) and (c)"
        while True:
            m3 = re.match(r'\s*(?:,|or|and|to|,\s*or|,\s*and)\s*' + LAB, rest)
            if not m3: break
            alts.append(m3.group(1)); rest = rest[m3.end():]
    # prefix form: "clause (b) of sub-section (2) of section 5"
    pre = []
    mp = PRE.search(x['before'].rstrip())
    if mp and re.search(r'of\s+(?:the\s+)?$', x['before'].rstrip() + ' ') :
        pre = [g[1] for g in PRE1.findall(mp.group(1))][::-1]
    paths = []
    full = labs + pre
    if full or True:
        paths.append(full)
    def typ(l): return 'd' if l[0].isdigit() else ('u' if l.isupper() else 'l')
    for a in alts:   # an alternative replaces the deepest label of the same type
        k = max((i for i, l in enumerate(labs) if typ(l) == typ(a)), default=len(labs) - 1)
        paths.append(labs[:k] + [a] + pre)
    return m.group(1), paths

rows = []
stat = collections.Counter()
for x in L:
    tgt = by_cms.get(x['cms'])
    tb = base_of(tgt['title'])
    num, paths = parse(x, tb)
    for path in paths or [[]]:
        pid = tb + ''.join(f'({l})' for l in path)
        if not path:
            res = 'section_only'
        elif pid in omitted:
            res = 'OMITTED_TARGET'
        elif pid in ids:
            res = 'ok'
        else:
            # does some prefix exist? which level fails?
            k = len(path)
            while k and tb + ''.join(f'({l})' for l in path[:k]) not in ids:
                k -= 1
            res = f'MISSING_at_level_{k+1}'
        stat[res if not res.startswith('MISSING') else 'MISSING'] += 1
        rows.append(dict(source=x['item'], ref=(x['text'] + ' ' + x['after'][:30]).strip(),
                         before=x['before'][-60:], target=tgt['title'], path=pid, result=res))

with open(sys.argv[4], 'w', newline='', encoding='utf-8') as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
print(dict(stat), 'total checks', len(rows))
