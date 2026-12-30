import random,json
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
from collections import defaultdict
s=bin(int((root/'Universal.hex').read_text().strip().replace('\n',''),16))[2:].zfill(433344)
p=iter(s)
def rec():
 if next(p)=='1':return None
 w=int(next(p));assert next(p)=='0'
 d=int(next(p));q=0
 while next(p)=='0':q=q*2+int(next(p))
 return (q,w,2*d-1)
T=[]
for i in range(8042):
 u=rec();assert u==rec()
 T.append(u)
assert next(p,None)==None
def paired(x):return ''.join('1'+b for b in x)
def frame(x):return paired('1101000000000'+''.join('011'+b+'000000000' for b in '1'+x))
def run(m,x):
 v=''.join('0' if a==None else '1'+str(w)+str(d)+('00' if e==None else '1'+str(e))+'1'*r+'0' for a in m for r,w,d,e in [a or (0,0,0,0)])+'1'
 ini=frame('0'*len(v)+'1'+v+x)+'011'
 mem=defaultdict(int,enumerate(map(int,paired(x))))
 src=h=0;out=''
 while m[2*src+mem[h]]:
  src,mem[h],d,e=m[2*src+mem[h]];h=max(0,h+2*d-1)
  if e!=None:out+=str(e)
 tape=defaultdict(int,enumerate(map(int,ini)))
 right=len(ini);h=q=cnt=0;got=''
 while T[2*q+tape[h]]:
  q,w,d=T[2*q+tape[h]]
  if h==right:
   got+=str(w);right+=1;assert out.startswith(got)
  tape[h]=w;h+=d;cnt+=1;assert cnt<5000000
 assert got==out and h==len(ini)-3-len(frame(out))
 assert ''.join(str(tape[i]) for i in range(h,right))==frame(out)+'01'+'0'*len(out)+'1'
 return dict(machine=m,input=x,output=got,steps=cnt,position=h)
random.seed(458)
runs=[]
for i in range(60):
 n=random.randint(1,5)
 m=[(random.randint(j+1,n),random.randrange(2),random.randrange(2),random.choice([None,1,0])) for j in range(n) for _ in range(2)]+[None,None]
 runs.append(run(m,''.join(random.choices('01',k=random.randrange(8)))))
assert sum(t["steps"] for t in runs)==38837698
print(json.dumps(runs, separators=(',',':')))
