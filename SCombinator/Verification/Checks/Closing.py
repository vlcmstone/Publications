from pathlib import Path
import json,itertools
# Isolate the closing routine. Columns increase to the left.
# Index -1 stores the one required zero immediately right of the origin.
if not __debug__: raise RuntimeError('Assertions required')
R=Path(__file__).resolve().parents[1]
p=R/'Extensions/Producer'
s=''.join(format(int(x,16),'04b') for x in ''.join((p/'Compact.hex').read_text().split()))
assert len(s)==66552 and 1315029+648*(2*len(s)+1+81)==87619557
T=[]
while s:
 if s[0]=='1':T.append(None);s=s[1:];continue
 assert s[2]=='0'
 a=int(s[1]);d=1-2*int(s[3]);q=0;s=s[4:]
 while s[0]=='0':q=2*q+int(s[1]);s=s[2:]
 assert q<828
 s=s[1:];T.append((a,d,q))
assert len(T)==3312 and T[::2]==T[1::2]
Q=json.loads((p/'Map.json').read_text())['erase1']
n=st=0
for r in [*range(9),16,32,64,128,256]:
 for w in (itertools.product(range(2),repeat=r) if r<9 else [(1,)*r,(0,)*r,tuple(i%2 for i in range(r))]):
  t=bytearray([1])*(40*r+160)
  for i,b in enumerate(w):t[8*i:8*i+8]=bytes([int(i==0),1,1,1,1,1,1,b])
  t[8*r]=int(r==0);t[8*r+6]=0
  t[-1]=0;i,q,k=1,Q,0
  while (op:=T[4*q+2*t[i]]) is not None:
   t[i],d,q=op;i+=d;k+=1;assert -1<=i<len(t)-1 and k<=34*r*r+100*r+85,(r,i,k,q)
  assert k==34*r*r+100*r+85 and i==34*r+60
  answer='1101'+'0'*9+''.join('011'+str(b)+'0'*9 for b in (1,*w))
  assert ''.join(map(str,t[i:8*r+7:-1]))==''.join('1'+c for c in answer)+'0'
  n+=1;st+=k
print('closing cases',n,'steps',st)
u,v=[(R/'Evidence/Windows'/('window-'+x+'.txt')).read_text().strip() for x in ('zero-156054953','repeat-167101666')]
assert len(u)==len(v)==53738 and u[0]!=v[0] and u[1:]==v[1:]
print('collision',len(u)-1)
