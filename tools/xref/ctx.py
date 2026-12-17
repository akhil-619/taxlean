"""Build per-link context: text before/after the anchor in the same leaf block."""
import json,re,sys
from bs4 import BeautifulSoup, NavigableString
sys.path.insert(0,'.')
from provisions import clean
items=json.load(open(sys.argv[1]))['items']
LINK=re.compile(r"ShowMainContent\('([^']*)'\s*,\s*'([^']*)'\s*,\s*'([^']*)'")
out=[]
for it in items:
    s=BeautifulSoup(it['fields']['documentContent'] or '','lxml'); clean(s)
    for a in s.find_all('a',href=True):
        m=LINK.search(a['href'])
        if not m: continue
        blk=a.find_parent(['td','p']) or a.parent
        MARK='\u2063'
        a.insert_before(NavigableString(MARK)); a.insert_after(NavigableString(MARK))
        full=blk.get_text(' ',strip=False)
        full=re.sub(r'\s+',' ',full)
        i=full.index(MARK); j=full.index(MARK,i+1)
        out.append(dict(item=it['title'],cms=m.group(3).strip(),text=re.sub(r'\s+',' ',a.get_text(' ')).strip(),
             before=full[max(0,i-120):i].replace(MARK,''),after=full[j+1:j+80].replace(MARK,'')))
        for x in blk.find_all(string=MARK): x.extract()
json.dump(out,open(sys.argv[2],'w'),ensure_ascii=False)
print(len(out))
