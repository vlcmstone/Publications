"""Decode the pinned binary bytes directly. Keep each label side and each intermediate
constraint separate. Emit a second, kernel-checkable representation, not an optimizer."""
from pathlib import Path
import json,re,hashlib
def emit(u,work):
    p=u/'Extensions/Producer'
    raw=(p/'Compact.hex').read_text()
    bitstring=''.join(f'{int(c,16):04b}' for c in raw if not c.isspace())
    records=[]
    s=0
    while s<len(bitstring):
        start=s
        w=''
        while bitstring[s]=='0':w+=bitstring[s+1];s+=2
        s+=1
        assert not w or len(w)>=2 and not w[2:].startswith('0')
        n=int(w[2:] or '0',2)
        assert n<828
        records.append(0 if not w else 1+4*n+int(w[:2],2))
    assert len(records)==3312 and records[::2]==records[1::2]
    packed=records[::2]
    def spell(k):
        if not k:return '1'
        q,b=divmod(k-1,4)
        return ''.join('0'+c for c in f'{b:02b}'+(f'{q:b}' if q else ''))+'1'
    assert ''.join(spell(k)*2 for k in packed)==bitstring
    mapping=json.loads((p/'Map.json').read_text())
    lines=[line.split() for line in (p/'Scan.txt').read_text().splitlines()]
    assert len(mapping)==len(lines)==349 and set(mapping)=={a for a,_,_ in lines}
    assert mapping['boot']==0 and mapping['head']==96 and mapping['erase1']==508
    edges=[];extra=[];visits=0;checks=0;excl=0;ends=[];unique=set();reached={'boot'}
    for _ in range(len(lines)):
        for a,l,r in lines:
            if a in reached:
                reached.update(str(t.split(',')[2]) for t in (l,r) if t not in ('!','-'))
    assert reached==set(mapping)
    for a,l,r in lines:
        for i,col in enumerate((l,r)):
            q=mapping[a]
            if col=='-':excl+=1;continue
            if col=='!':assert a=='end' and not packed[2*q+i];ends.append(i);continue
            w,d,t,*m=col.split(','); delta=int(d); mask=m[0] if m else ''
            assert 0<abs(delta)<=40 and re.fullmatch('[1-8]*',mask)
            if '8' in mask:extra.append([a,i])
            flags=0
            for j in range(abs(delta)):
                forced=j>0 and str((j-1)%8+1) in mask
                if forced:flags+=2**j;visits+=1
                if j:assert q not in (96,508)
                target=set()
                for b in ([i] if j==0 else [0] if forced else [0,1]):
                    checks+=1
                    unique.add(2*q+b)
                    k=packed[2*q+b]
                    assert k>0 and (k-1)%4==2*(b if j else int(w))+int(delta<0)
                    target.add((k-1)//4)
                q,=target
            assert q==mapping[t]
            edges.append([mapping[a],i,int(w),int(delta<0),abs(delta),flags,mapping[t]])
    assert (len(edges),excl,visits,checks,len(unique),ends)==(558,138,246,1844,1479,[0,1])
    out=dict(bits=len(bitstring),records=len(records),states=len(packed)//2,labels=len(lines),
             edges=len(edges),excluded=excl,stops=len(ends),restricted=visits,checks=checks,
             uniqueReads=len(unique),oldSpuriousStarts=extra,
             binarySHA256=hashlib.sha256(bytes.fromhex(raw)).hexdigest())
    print(json.dumps(out))
    (work/'counts.json').write_text(json.dumps(out,indent=2)+'\n')
    # 32 little-endian base 4096 digits per page. The last page has zero padding.
    pages=[sum(k<<(12*j) for j,k in enumerate(packed[i:i+32])) for i in range(0,len(packed),32)]
    assert [(pages[k//32]>>(12*(k%32)))%4096 for k in range(1656)]==packed
    def tree(lo,hi):
        if hi==lo+1:return str(pages[lo])
        mid=(lo+hi)//2
        return f'(if i < {mid} then {tree(lo,mid)} else\n   {tree(mid,hi)})'
    template=Path(__file__).with_name('Table.in').read_text()
    groups=[]
    for i in range(0,len(edges),18):
        es=',\n   '.join('⟨'+','.join(map(str,row))+'⟩' for row in edges[i:i+18])
        label=f'group{i//18}'
        groups.append(f'def {label} : List PathSpec :=\n  [{es}]\ntheorem {label}_ok : {label}.all check = true := by decide +kernel\n')
    data=template.replace('PAGES',tree(0,len(pages))).replace('ENDSTATE',str(mapping['end']))
    data=data.replace('GROUPS','\n'.join(groups)).replace('LABELS',' ++ '.join(f'group{i}' for i in range(len(groups))))
    data=data.replace('PROOFS',', '.join(f'group{i}_ok' for i in range(len(groups))))
    (work/'ArticleTable.lean').write_text(data)
