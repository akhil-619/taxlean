"""Resolve every reference from the Income-tax Rules, 2026 to a provision of the
Income-tax Act, 2025, down to clause level. Footnotes excluded. Other Acts skipped."""
import json, re, csv, sys, html as H
from collections import Counter
RULES, PROVS, OUT = sys.argv[1:4]
ids = {x['id'] for x in json.load(open(PROVS))}
sections = {i.split('(')[0] for i in ids}
P = r'\(\s*([0-9]+[A-Z]?|[a-z]{1,4}|[A-Z]{1,3})\s*\)'          # one bracket level
def clean(h):
    h = re.sub(r'(?is)<style.*?</style>', '', h or '')
    i = h.find('class="footprint" id="fn')
    if i > 0: h = h[:h.rfind('<', 0, i)]
    return re.sub(r'\s+', ' ', H.unescape(re.sub(r'<[^>]+>', ' ', h)))
OTHER = re.compile(r'^\s*(?:,\s*)?(?:of|under|in)\s+the\s+(?!Act\b|said Act\b|Income-tax Act, 2025)([A-Z][\w\'\-]*(?:\s+[\w\(\)\'\-,]+){0,12}?\s+(?:Act|Code|Ordinance|Rules|Regulations))', re.I)
PRE = re.compile(r'((?:(?:sub-clause|clause|sub-section|item|sub-item)\s*' + P + r'\s*(?:of\s+)?)+)$')
rows = []
for it in json.load(open(RULES))['items']:
    t = clean(it['fields'].get('documentContent'))
    for m in re.finditer(r'\bsections?\s+((?:\d+[A-Z]?(?:\s*' + P + r')*\s*(?:,|and|or|to)?\s*)+)', t):
        tail = t[m.end(): m.end() + 140]
        if OTHER.match(tail): continue                                      # another Act
        if re.match(r'\s*of\s+the\s+Income-tax Act,\s*1961', tail): continue
        pre = PRE.search(t[max(0, m.start() - 120): m.start()])
        prefix = re.findall(P, pre.group(1)) if pre else []
        for one in re.finditer(r'(\d+[A-Z]?)((?:\s*' + P + r')*)', m.group(1)):
            sec = one.group(1)
            parts = re.findall(P, one.group(2))
            # "clause (b) of sub-section (2) of section 11" -> 11(2)(b): prefix is innermost-first
            if prefix and one.start() == 0: parts = parts + prefix[::-1]
            ref = sec + ''.join(f'({x})' for x in parts)
            if sec not in sections: status = 'section missing'
            elif ref in ids: status = 'ok'
            else:
                # longest existing prefix, for triage
                k = len(parts)
                while k and (sec + ''.join(f'({x})' for x in parts[:k])) not in ids: k -= 1
                status = 'clause missing' if k < len(parts) else 'ok'
            rows.append({'rule': it['title'], 'ref': ref, 'status': status,
                         'context': t[max(0, m.start() - 110): m.end() + 60]})
with open(OUT, 'w', newline='', encoding='utf-8') as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
print('references to the Act:', len(rows), Counter(r['status'] for r in rows))
