"""Vector plates from the frozen witness data. No long simulation."""
from pathlib import Path
import json
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from matplotlib import get_data_path
for n,suffix in [('UI',''),('UIB','-Bold')]:
 pdfmetrics.registerFont(TTFont(n,str(Path(get_data_path())/'fonts/ttf'/('DejaVuSans'+suffix+'.ttf'))))
from reportlab.lib.colors import HexColor
from itertools import accumulate
here=Path(__file__).resolve().parent
load=lambda k:json.loads((here.parent/'Evidence'/(k+'.json')).read_text())
ink='#142B3B';green='#00685D';orange='#AA481F';gray='#516575';light='#DDE6E5'
native=load('Native110')['jobs'][0]
assert (native['first'],native['through'],native['word'])==(8222770291,8222770419,'0')
both111='111' in load('Status')['complete']
if both111:
 assert load('Native111')['jobs'][0]['first']==8255904263
runs=[load('Long'+n)['final'] for n in ('110','111')]
prefix=load('LongInputs')['result']
for r in runs:
 assert r['first']==r['sealed']==r['flat']==r['events'][-1][0]
 assert r['N']==r['first']+128 and r['word']==r['raw']
 assert [a['word'] for a in r['summary']]==[r['word']]*2
assert prefix['100']['first']==-1 and prefix['100']['N']==16777216
# Counts from the formulas for Z. The cost of put is 12 plus the inserted head.
A,B,G=6,12,12
def op(a,w):return a+sum(12+h for h in w)
def forest(n):
 if n<2:return n*[B]
 return [op(B,forest((n-1)//2))]+([B] if n%2==0 else [])
def tile(h,s,k):
 return [op(B,forest(h+s+1)+[G,B,op(A,[A]*s)])]+[B]*s+[A]*(h+k+1-s)
bottom=tile(1,1,2)+tile(2,0,3)+tile(2,2,3)+[A]
P=325416-16-sum(x+6 for x in bottom)
# Open calculation from the paper. Integers other than 1 are opaque masses.
def ap(t,*args):
 for a in args:t=(t,a)
 return t
def mass(t):return t if type(t)==int else mass(t[0])+mass(t[1])
def first(t):
 a=[]
 while type(t)!=int:t,b=t;a.append(b)
 assert t==1 and len(a)>=3
 f,g,x=a.pop(),a.pop(),a.pop()
 return ap(f,x,(g,x),*reversed(a)),mass(x)-1
S=1;T=(1,1);F=(T,1);J=ap(F,1,F,F)
boot=ap((1,(1,ap(1,F,T))),(T,(1,P)))
seed=ap(1,boot,31,(T,679547-1-mass(boot)-31-2))
def deltas(t,n):
 out=[]
 for i in range(n):t,d=first(t);out.append(d)
 return out
begin=deltas(seed,13);after=deltas(J,128)
assert after==load('Blind')['increments'][:128] and after[0]==0 and min(after[1:])>0
vals=[679547]+[679547+s for s in accumulate(begin)]
sample=load('SizeSample')['tuples']
assert len(sample)==3 and {t['name'] for t in sample}=={'110','111','100'}
for row in sample:
 series=row['samples']; assert len(series)==80 and series==sample[0]['samples']
 assert [a[0] for a in series]==list(range(16))+list(range(1024,65537,1024))
 assert [int(a[1],16) for a in series[:14]]==vals
 assert [int(a[2],16) for a in series[:13]]==begin
 assert all(int(a[2],16)%2==a[3] for a in series[:-1])
 assert all(int(a[1],16)<int(b[1],16) for a,b in zip(series,series[1:]))
 r=prefix[row['name']]
 assert row['channel']==r['channel'] and row['seed']==r['seed']
 c=next(x for x in r['checks'] if x['i']==65536)
 assert all(c[k]==v for k,v in row['final'].items())
vals=[int(a[1],16) for a in series[:14]]
shift=[0]+list(accumulate(after))
timing={r['name']:dict(date=r['first'],post=r['N'],word=r['word'],provisional=r['events'][0][0],bits=r['windows'][1]['bits']) for r in runs}
timing['100']=dict(prefix=16777216,signal=False,bits=prefix['100']['final']['bits'])
(here/'Series.json').write_text(json.dumps(dict(prefixLeaves=vals,deltaPost=after,offsetLeaves=shift,dates=timing),indent=2))
scale=1.0
def text(x,y,s,n=9,color=ink,bold=False):
 c.setFont('UIB' if bold else 'UI',max(9.55,n)*scale);c.setFillColor(HexColor(color));c.drawString(x,y,str(s))
def line(x,y,a,b,color=light,w=.65):
 c.setStrokeColor(HexColor(color));c.setLineWidth(w);c.line(x,y,a,b)
def pt(x,y,col,r=2):
 c.setFillColor(HexColor(col));c.circle(x,y,r,stroke=0,fill=1)
def strip(x,y,bits,w):
 for j,b in enumerate(bits):
  c.setFillColor(HexColor(green if b=='1' else light));c.rect(x+j*w,y,w-.65,9,stroke=0,fill=1)
c=Canvas(str(here/'Growth.pdf'),pagesize=(490,483),invariant=1,initialFontName="UI")
c.setTitle('Three inputs and the two observation times')
assert both111
text(8,465,'A    Head contractions on three tapes',13,ink,True)
for x,t in [(8,'Tape'),(62,'Raw bit'),(136,'First emission'),(262,'Validation'),(387,'128 steps later')]:
 text(x,443,t,10,gray)
for i,r in enumerate(runs):
 y=423-19*i
 for x,t in [(8,r['name']),(62,r['word']),(136,format(r['events'][0][0],',')),(262,format(r['first'],',')),(387,'Unchanged')]:
  text(x,y,t,11,green if x>=262 else ink,True)
text(8,382,'100',11,ink,True)
text(62,382,'No signal in 16,777,216 steps. The source invariant proves divergence.',10,orange)
text(8,362,'Node and Wolfram Language completed both successful runs.',10,gray)
line(8,350,482,350)
text(8,331,'B    Unfolded leaf count',11,ink,True);text(268,331,'C    Individual leaf increments',11,ink,True)
text(8,315,'All three inputs, first 13 steps',9,gray);text(268,315,'Both returns, first 20 steps from j',9,gray)
def plot(v,x,y,w,h,top,labels):
 for val,label in labels:
  b=y+h*val/top;line(x,b,x+w,b);text(x-34,b-3,label,9,gray)
 for i,a in enumerate(v):
  u=x+i*w/(len(v)-1);b=y+h*a/top
  if len(v)>14:line(u,y,u,b,green,1)
  pt(u,b,orange if a==0 else green,2.4)
 for i in (0,len(v)//2,len(v)-1):text(x+i*w/(len(v)-1)-3,y-14,i,9)
m=max(vals)
plot(vals,47,218,180,83,m,[(0,'0'),(m/2,'%.1f M'%(m/2e6)),(m,'%.1f M'%(m/1e6))])
plot(after[:20],303,218,173,83,30,[(0,'0'),(15,'15'),(30,'30')])
c.setStrokeColor(HexColor(ink));c.setLineWidth(1.2);c.circle(303,218,4.2,stroke=1,fill=0)
line(306,222,323,259,ink,.7);text(325,260,'flat',9,ink,True)
text(87,188,'Head step k',9);text(326,188,'Offset from validation',9)
text(8,166,'D    Last 64 growth parities at each observation',11,ink,True)
for i,(l,b) in enumerate([('110 at j',runs[0]['windows'][1]['bits']),('111 at j',runs[1]['windows'][1]['bits']),('100 at prefix end',prefix['100']['final']['bits'])]):
 assert len(b)==64;text(8,143-i*21,l,9);strip(102,142-i*21,b,5.9)
text(8,79,'Dark = 1. Light = 0. The flat step is outside the first two strips.',9,gray)
text(8,55,'E    Leaves added since validation at offsets r',11,ink,True)
for i,j in enumerate([0,1,2,4,8,16,32,64,128]):
 x=10+i*53;text(x,34,'+'+str(j),9,gray);text(x,17,format(shift[j],','),10,green,True)
c.save()
c=Canvas(str(here/'Square.pdf'),pagesize=(480,158),invariant=1,initialFontName="UI")
c.setTitle('Two branch events after preparation')
for i,j in [(0,0),(1,0),(0,1),(1,1)]:
 x=34+i*148;y=32+j*88
 if i==0:line(x+5,y,x+143,y,green,1.3);text(x+68,y+6,'a',10,green)
 if j==0:line(x,y+5,x,y+83,green,1.3);text(x+6,y+40,'b',10,green)
 if i==0:
  for dy in (-3,3):line(x+136,y+dy,x+142,y,green,1.3)
 if j==0:
  for dx in (-3,3):line(x+dx,y+76,x,y+82,green,1.3)
 pt(x,y,ink,4);text(x-12,y+(-17 if j==0 else 11),[['P','P + b'],['P + a','P + a + b']][i][j],9,ink,True)
for j,t in enumerate(['Two pending addresses a and b','of visible active parents.','','Each edge adds one address.','Both orders give the same tree.','No single contraction publishes both.','','The middle terms are incomparable.']):text(232,133-16*j,t,10 if j<2 else 9,green if j<2 else ink,j<2)
c.save()
