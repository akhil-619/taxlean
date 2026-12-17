import json,collections,re,sys
sys.path.insert(0,'.')
from provisions import succ
n=json.load(open(sys.argv[1]))
prov=[x for x in n if x['kind'] not in('table','explanation','note','root','paragraph')]
c=collections.Counter(x['id'] for x in prov)
dups=[k for k,v in c.items() if v>1]
kids=collections.defaultdict(list)
for x in prov:
    lbl=re.search(r'\(([^()]*)\)$',x['id'].split('#')[0]).group(1)
    kids[x['parent']].append(lbl)
gaps=[]
for p,ls in kids.items():
    for a,b in zip(ls,ls[1:]):
        nxt={a+'a'} if a=='z' else ({a[:-1]+chr(ord(a[-1])+1)} if len(a)==2 and a[0]=='z' else set())
        if b in ('a','i','A','I','1') or b in nxt: continue
        if succ(a)!=b and not (len(a)==1 and len(b)==1 and ord(b)==ord(a)+1) and not (a[0].isdigit() and b[0].isdigit() and b.startswith(a.rstrip('0123456789') or a) ) and not re.fullmatch(r'\d+[A-Z]+',b) and not re.fullmatch(r'\d+[A-Z]+',a):
            gaps.append((p,a,b))
om=sum(1 for x in prov if x.get('omitted'))
print('provision nodes',len(prov),'omitted',om,'dup ids',len(dups),'sibling breaks',len(gaps))
print('dups sample',dups[:12])
print('breaks sample',gaps[:25])
