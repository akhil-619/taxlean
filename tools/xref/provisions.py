"""Step 1: break each item's HTML into a provision tree.
Usage: python3 provisions.py <act.json> <out.json> [title ...]   (titles = test subset)
Output: list of {id, item, label_path, kind, text, parent}
"""
import json, re, sys, collections
from bs4 import BeautifulSoup, NavigableString

ROMAN = re.compile(r'^(?=[ivxl]+$)l?x{0,3}(ix|iv|v?i{0,3})$')
UROMAN = re.compile(r'^(?=[IVXL]+$)L?X{0,3}(IX|IV|V?I{0,3})$')
LBL = re.compile(r'^(?:\d+[a-z]?\s*\[\s*)?\(\s*([0-9]+[A-Z]*|[ivxl]{1,7}|[a-z]{1,3}|[IVXL]{1,7}|[A-Z]{1,4})\s*\)\s*\]?\s*')
SECHEAD = re.compile(r'^([0-9]+[A-Z]*)\s*\.\s*')

def prev_letter(s):
    """'i' -> 'h', 'za' -> 'z'?, used to tell clause (i) from sub-clause (i)."""
    if len(s) == 1:
        return chr(ord(s) - 1)
    return s[:-1] + chr(ord(s[-1]) - 1) if s[-1] > 'a' else s[:-1]

def classify(lbl, last):
    """last: dict level -> last label seen at that level (within current parent chain)."""
    if lbl[0].isdigit():
        return 1
    if lbl.islower():
        if ROMAN.match(lbl):
            prev = last.get(2)
            if prev and prev_letter(lbl) == prev and 3 not in last:
                return 2          # (h) then (i): clause
            if prev and prev_letter(lbl) == prev and last.get(3) is None:
                return 2
            return 3
        return 2
    if UROMAN.match(lbl):
        prev = last.get(4)
        if prev and len(prev) == 1 and len(lbl) == 1 and chr(ord(lbl) - 1) == prev:
            return 4
        return 5
    return 4

def item_base(title):
    m = re.match(r'(Section|Schedule)\s+(\S+)', title)
    return (m.group(2) if m.group(1) == 'Section' else 'Sch' + m.group(2))

def clean(soup):
    for x in soup.find_all('style'): x.decompose()
    foot = [x.extract() for x in soup.select('div.footprint')]
    return foot

def blocks(soup):
    """Yield (kind, label_or_None, text, indent_mm) in document order, leaf blocks only."""
    for el in soup.find_all(['p', 'table']):
        if el.find_parent('table'):
            continue
        if el.name == 'p':
            if el.find_parent('div', class_='footprint'):
                continue
            t = el.get_text(' ', strip=True)
            if t:
                yield ('p', None, t, None)
        elif 'list' in (el.get('class') or []):
            m = re.search(r'margin-left:\s*([\d.]+)mm', el.get('style') or '')
            ind = float(m.group(1)) if m else 0.0
            for tr in el.find_all('tr', recursive=False) or el.find_all('tr'):
                tds = tr.find_all('td', recursive=False)
                if not tds:
                    continue
                lab = tds[0].get_text('', strip=True).replace(' ', '')
                body = ' '.join(td.get_text(' ', strip=True) for td in tds[1:]).strip()
                yield ('row', lab, body, ind)
        else:
            yield ('table', None, el.get_text(' | ', strip=True), None)

ROMANS = ['i','ii','iii','iv','v','vi','vii','viii','ix','x','xi','xii','xiii','xiv','xv','xvi','xvii','xviii','xix','xx',
          'xxi','xxii','xxiii','xxiv','xxv','xxvi','xxvii','xxviii','xxix','xxx']

def succ(l):
    if l.isdigit(): return str(int(l) + 1)
    if l in ROMANS[:-1]: return ROMANS[ROMANS.index(l) + 1]
    if l.upper() in [r.upper() for r in ROMANS[:-1]] and l.isupper():
        return ROMANS[[r.upper() for r in ROMANS].index(l) + 1].upper()
    if len(l) == 1 and l.isalpha(): return chr(ord(l) + 1)
    return None

def kind_of(l):
    if l[0].isdigit(): return 'sub-section'
    if l.islower(): return 'sub-clause' if ROMAN.match(l) and l not in ('i', 'v', 'x', 'l') else 'clause/sub-clause' if ROMAN.match(l) else 'clause'
    return 'sub-item' if UROMAN.match(l) and l not in ('I', 'V', 'X', 'L') else 'item'

LBLCELL = re.compile(r'^(?:\d+[a-z]?\s*\[)?\(\s*([0-9]+[A-Z]*|[ivxl]{1,7}|[a-z]{1,3}|[IVXL]{1,7}|[A-Z]{1,4})\s*\)\]?$')
NOTE = re.compile(r'^Note\s*(\d+)\s*[.:]?\s*[—-]*\s*')

def parse_item(it):
    title = it['title']
    base = item_base(title)
    soup = BeautifulSoup(it['fields'].get('documentContent') or '', 'lxml')
    clean(soup)
    nodes = [dict(id=base, item=title, kind='root', text='', parent=None, depth=-1)]
    stack = [(-1, base)]          # (depth, id); depth -1 = item / note root
    head_seen = False

    def attach_depth(d):
        while stack and stack[-1][0] >= d:
            stack.pop()
        return stack[-1][1]

    def add(d, lbl, text, kind=None):
        parent = attach_depth(d)
        nid = f'{parent}({lbl})'
        omitted = bool(re.fullmatch(r'\s*\d*\s*\[\s*\*+\s*\]\s*', text))
        nodes.append(dict(id=nid, item=title, kind=kind or kind_of(lbl), text=text, parent=parent, depth=d,
                          omitted=omitted))
        stack.append((d, nid))
        # inline siblings: "(vii) section 48 ; (viii) section 49"
        nx = succ(lbl)
        if nx:
            m = re.search(r'[;,]\s*(?:and\s+|or\s+)?\(\s*' + re.escape(nx) + r'\s*\)\s+', text)
            if m:
                nodes[-1]['text'] = text[:m.start() + 1]
                add(d, nx, text[m.end():], kind)

    def attach_text(d, t):
        parent = attach_depth(d)   # closing words belong to the node above this depth
        stack.append((d - 0.5, parent)) if False else None
        for n in reversed(nodes):
            if n['id'] == parent:
                n['text'] += (' ' if n['text'] else '') + t
                break

    for kind, lab, text, ind in blocks(soup):
        if kind == 'p':
            t = text
            m = SECHEAD.match(t)
            if m and m.group(1) == base and not head_seen:
                head_seen = True
                t = t[m.end():]
            mp = re.match(r'^([0-9]+[A-Z]*)\s*\.\s*(?=\(|[A-Z])', t) if base.startswith('Sch') else None
            if mp:                                   # schedule paragraph "2 . (1) ..."
                attach_depth(-0.5)
                pid = f'{base}/{mp.group(1)}'
                nodes.append(dict(id=pid, item=title, kind='paragraph', text='', parent=base, depth=-0.5))
                stack.append((-0.5, pid))
                t = t[mp.end():]
                if not LBL.match(t):
                    nodes[-1]['text'] = t; continue
            m = NOTE.match(t)
            if m:
                attach_depth(0.5)            # keep the sub-section (depth 0), drop deeper
                parent = stack[-1][1]
                nid = f'{parent}/Note{m.group(1)}'
                nodes.append(dict(id=nid, item=title, kind='note', text='', parent=parent, depth=0.5))
                stack.append((0.5, nid))
                t = t[m.end():]
                if not t: continue
            m = LBL.match(t)
            if m:
                lbl = m.group(1)
                rest = t[m.end():]
                labels = [lbl]
                while True:                          # "(4)( a )( i ) text"
                    m2 = LBL.match(rest)
                    if not m2: break
                    labels.append(m2.group(1)); rest = rest[m2.end():]
                for k, l in enumerate(labels):
                    if l[0].isdigit(): d = 0
                    elif l.isupper(): d = 0.97
                    elif ROMAN.match(l):
                        prevc = next((i for dd, i in reversed(stack) if dd == 0.9), None)
                        pl = re.search(r'\(([^()]*)\)$', prevc).group(1) if prevc else None
                        d = 0.9 if (pl and len(l) == 1 and len(pl) == 1 and ord(l) == ord(pl) + 1) else 0.95
                    else: d = 0.9
                    add(d, l, rest if k == len(labels) - 1 else '')
                continue
            if re.match(r'Explanation', t):
                nodes.append(dict(id=f'{stack[-1][1]}/Expl', item=title, kind='explanation', text=t,
                                  parent=stack[-1][1], depth=9))
                continue
            if re.fullmatch(r'TABLE.{0,80}', t) and t.upper() == t:
                nodes[-1]['text'] += ' ' + t      # table caption; keep list context
            elif stack[-1][0] >= 1:
                attach_text(1, t)      # closing words after a list: back to sub-section level
            else:
                attach_text(99, t)
        elif kind == 'row':
            d = 1 + int(round((ind or 0) / 15.0))
            m = LBLCELL.match(lab or '')
            mb = LBL.match(text) if (not lab or m) else None
            if mb:                               # label written inside the text cell: "( a )\t..."
                if m:
                    add(d, m.group(1), '')
                add(d + 0.5, mb.group(1), text[mb.end():])
            elif m:
                add(d, m.group(1), text)
            else:
                t2 = ((lab or '') + ' ' + text).strip()
                above = [x for x in stack if x[0] < d]
                if len(above) <= 1 and any(x[0] == d for x in stack):
                    # parent would be the bare item: text closes the depth-d node itself ("where,—")
                    while stack[-1][0] > d: stack.pop()
                    for nn in reversed(nodes):
                        if nn['id'] == stack[-1][1]:
                            nn['text'] += ' ' + t2; break
                else:
                    attach_text(d, t2)
        else:
            parent = stack[-1][1]          # table sits under the current node; stack untouched
            nodes.append(dict(id=f'{parent}/table', item=title, kind='table', text=text, parent=parent, depth=9))
    for n in nodes:
        n.pop('depth', None)
    return nodes

def main():
    src, out = sys.argv[1], sys.argv[2]
    want = set(sys.argv[3:])
    items = json.load(open(src))['items']
    allnodes = []
    for it in items:
        if want and it['title'] not in want:
            continue
        allnodes += parse_item(it)
    ids = collections.Counter(n['id'] for n in allnodes)
    # de-duplicate ids (e.g. two tables under one node) with #n suffix
    seen = collections.Counter()
    for n in allnodes:
        if ids[n['id']] > 1:
            seen[n['id']] += 1
            if seen[n['id']] > 1:
                n['id'] += f'#{seen[n["id"]]}'
    json.dump(allnodes, open(out, 'w'), ensure_ascii=False, indent=0)
    kinds = collections.Counter(n['kind'] for n in allnodes)
    dup = sum(1 for k, v in ids.items() if v > 1 and not k.endswith(('/table', '/Expl')))
    print('items', len({n['item'] for n in allnodes}), 'nodes', len(allnodes), dict(kinds), 'dup ids', dup)

if __name__ == '__main__':
    main()
