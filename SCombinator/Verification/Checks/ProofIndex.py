from pathlib import Path
import sys,re,csv,json
assertions=__debug__
if not assertions:raise RuntimeError("Enable assertions")
p=Path(sys.argv[1])
s=(p/'Claims.md').read_text()
rows=list(csv.DictReader((p/'Evidence/Dependencies.tsv').open(),delimiter='\t'))
names={x['name']:i for i,x in enumerate(rows)}
assert len(rows)==len(names)==16815
def ints(t):return [int(i) for i in t.split(',') if i.strip()]
deps=[ints(r['direct']) for r in rows]
assert all(i==int(r['id']) for i,r in enumerate(rows))
closures={}
for n,name,size in re.findall(r'^(\d)\. (Fixed50\.\S+) \((\d+)\)',s,re.M):
 c=set();stack=[names[name]]
 while stack:
  i=stack.pop()
  if i not in c:c.add(i);stack.extend(deps[i])
 assert len(c)==int(size)
 closures[int(n)]=c
assert len(closures)==7 and len(set.union(*closures.values()))==16815
for i,sec in enumerate(s.split('## Additional claims')[0].split('## Appendix C.7')):
 count=0
 for line in sec.splitlines():
  if not line.startswith('|'): continue
  fields=line.strip('|').split('|')
  if len(fields)!=4 or not fields[2][0].isdigit():continue
  label,name,l,r=fields
  idx=names[name];roots=[j for j,c in closures.items() if idx in c]
  if i:assert int(l)==idx and ints(r)==roots,name
  else:assert ints(l)==roots and ints(r)==deps[idx],name
  count+=1
 assert count==(25 if i else 34)
 print('Index',i,count)
