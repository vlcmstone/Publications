"""Decode the actual file and compare the entire tape at producer cuts.
No imports from the generator, scan, producer simulator or refinement checker.
"""
from pathlib import Path
from itertools import product
from collections import Counter
import json
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parents[1]/'Extensions'/'Producer'
bits=''.join(format(t,'08b') for t in bytes.fromhex((root/'Compact.hex').read_text()))
assert len(bits)==66552 and bits.count('1')==19772
i=0
table=[]
for a in range(3312):
    digits=''
    while bits[i]=='0':
        digits+=bits[i+1]
        i+=2
    i+=1
    if not digits: row=None
    else:
        assert len(digits)>=2 and digits[2:3]!='0'
        q=int(digits[2:] or '0',2)
        assert q<828
        row=(q,int(digits[0]),1 if digits[1]=='1' else -1)
    if a%2: assert row==table[-1]
    table.append(row)
assert i==len(bits)

def pair(s): return ''.join('1'+c for c in s)
def frame(s): return pair('1101'+'0'*9+''.join(('011'+c).ljust(13,'0') for c in '1'+s))
def rec(t):
    if t is None: return '0'
    q,w,d,e=t
    return f'1{w}{d}'+('00' if e is None else '1'+str(e))+'1'*q+'0'
counts=Counter()
def check(m,x,limit,verbose=False):
    v=''.join(map(rec,m))+'1'
    seed=frame('0'*len(v)+'1'+v+x)+'011'
    tape={j for j,c in enumerate(seed) if c=='1'}
    right=len(seed)
    q=h=n=0
    data={j for j,c in enumerate(pair(x)) if c=='1'}
    pc=head=calls=0
    y=sent=''
    closing=False
    trace=[]
    while True:
        if q==96 and h==-2:
            assert not closing and sent==y
            pairpos=sum(len(rec(t)) for t in m[:2*pc])
            want={0,-1-8*pairpos,-2-8*head,len(seed)-2,right-1}
            want.update(-3-8*j for j in data)
            want.update(-5-8*j for j,c in enumerate(v) if c=='1')
            want.update(-6-8*j for j in range(len(y)))
            want.update(-7-8*j for j,c in enumerate(y) if c=='1')
            assert tape==want,(v,x,n,tape^want)
            counts['cuts']+=1
            if verbose: trace.append((n,pc,head,y))
            if calls==limit: break
            t=m[2*pc+int(head in data)]
            if t is None: closing=True
            else:
                pc,w,d,e=t
                if w: data.add(head)
                else: data.discard(head)
                head=max(0,head+2*d-1)
                if e is not None: y+=str(e)
                calls+=1
        a=4*q+2*int(h in tape)
        row=table[a]
        if row is None:
            assert closing and sent==y and right==len(seed)+len(y)
            assert h==-60-34*len(y)
            assert ''.join(str(int(k in tape)) for k in range(h,right))==frame(y)+'01'+'0'*(8*len(y)+6)+'0'+'0'*(len(seed)-3)+'1'+'0'*len(y)+'1'
            counts['halts']+=1
            if verbose:
                assert v=='11111100001' and len(seed)==653
                assert trace==[(19386,0,0,''),(20222,653,2344,(229,1,-1)),(21226,1,1,'1')]
                assert (n,h)==(21604,-94)
                print('section 7',v,len(seed),trace,n,h)
            break
        q,w,d=row
        if h==right:
            assert d==-1 and not closing
            if verbose: trace.append((n+1,h,a,row))
            right+=1
            sent+=str(w)
            counts['events']+=1
        assert h<right
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
        n+=1
        assert n<20000000
    counts['moves']+=n
    counts['cases']+=1
    return n
demo=check([(1,1,1,1),None,None,None],'',15,True)
counts.clear()
for t in json.loads((root/'Full.json').read_text()):
    assert check(t['machine'],t['input'],None)==t['steps']
print('historical',dict(counts))
states=[None]+list(product([0],[0,1],[0,1],[None,0,1]))
for m in product(states,repeat=2):
    for x in ('','0','1'):check(m,x,15)
print('combined',dict(counts))
assert demo==21604 and counts==dict(cuts=7396,events=4552,halts=120,moves=58840330,cases=567)
