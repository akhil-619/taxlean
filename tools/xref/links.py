"""Step 2 (linked refs) + checks 3a/3b for the IT Act 2025 JSON.
Usage: python3 links.py <act.json> <outdir>
"""
import json, re, sys, csv, collections
from bs4 import BeautifulSoup

src, outdir = sys.argv[1], sys.argv[2]
items = json.load(open(src))['items']

by_cmsid = {}
for it in items:
    f = it['fields']
    by_cmsid[str(f['sectionCMSID']).strip()] = it

def norm_num(s):
    return re.sub(r'\s+', '', str(s or '')).upper()

def item_key(it):
    t = it['title'].strip()
    m = re.match(r'(Section|Schedule)\s+(\S+)', t, re.I)
    return (m.group(1).lower(), norm_num(m.group(2))) if m else ('?', t)

SEC = re.compile(r'\b(section|sections|schedule)\s+([0-9]+[A-Z]*|[IVXL]+\b)', re.I)
ORD = {'first':'I','second':'II','third':'III','fourth':'IV','fifth':'V','sixth':'VI','seventh':'VII',
       'eighth':'VIII','ninth':'IX','tenth':'X','eleventh':'XI','twelfth':'XII','thirteenth':'XIII',
       'fourteenth':'XIV','fifteenth':'XV','sixteenth':'XVI'}
ORDRE = re.compile(r'\b(' + '|'.join(ORD) + r')\s+schedule', re.I)

def parse_target(text):
    """Return (kind, number) named in a piece of text, or None."""
    if not text:
        return None
    m = SEC.search(text)
    if m:
        k = 'schedule' if m.group(1).lower() == 'schedule' else 'section'
        return (k, norm_num(m.group(2)))
    m = ORDRE.search(text)
    if m:
        return ('schedule', ORD[m.group(1).lower()])
    m = re.match(r'\s*([0-9]+[A-Z]*)\b', text)   # bare "515(3)(b)"
    if m:
        return ('section?', norm_num(m.group(1)))
    return None

LINK = re.compile(r"ShowMainContent\('([^']*)'\s*,\s*'([^']*)'\s*,\s*'([^']*)'")
rows, kinds = [], collections.Counter()
for it in items:
    html = it['fields'].get('documentContent') or ''
    soup = BeautifulSoup(html, 'lxml')
    for s in soup.find_all('style'):
        s.decompose()
    for fn in soup.select('div.footprint'):
        fn.decompose()                       # footnotes excluded from graph
    for a in soup.find_all('a', href=True):
        m = LINK.search(a['href'])
        if not m:
            continue
        kind, idtype, cms = m.groups()
        kinds[(kind, idtype)] += 1
        text = a.get_text(' ', strip=True)
        aria = a.get('aria-label', '')
        tgt = by_cmsid.get(cms.strip())
        src_k = item_key(it)
        row = dict(source=it['title'], text=text, aria=aria, cmsid=cms, linkkind=kind, idtype=idtype,
                   target=tgt['title'] if tgt else '', problem='')
        if kind != 'Act' or idtype != 'CMSID':
            row['problem'] = 'other_link_kind'
        elif not tgt:
            row['problem'] = 'a_cmsid_missing'
        else:
            tk = item_key(tgt)
            pt, pa = parse_target(text), parse_target(aria)
            probs = []
            for lab, p in (('text', pt), ('aria', pa)):
                if p is None:
                    if lab == 'text':
                        probs.append('b_text_unparsed')
                    continue
                k, n = p
                if n != tk[1] or (k in ('section', 'schedule') and k != tk[0]):
                    probs.append(f'b_{lab}_mismatch')
            if 'of the Income-tax Act' not in aria and aria:
                probs.append('aria_other_act?')
            row['problem'] = ';'.join(probs)
        rows.append(row)

with open(f'{outdir}/linked_refs.csv', 'w', newline='', encoding='utf-8') as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
    w.writeheader(); w.writerows(rows)

c = collections.Counter()
for r in rows:
    for p in (r['problem'].split(';') if r['problem'] else ['ok']):
        c[p] += 1
print('items', len(items), 'unique cmsids', len(by_cmsid))
print('links', len(rows), dict(kinds))
print('rows clean', sum(1 for r in rows if not r['problem']))
for k, v in c.most_common():
    print(f'  {k}: {v}')
