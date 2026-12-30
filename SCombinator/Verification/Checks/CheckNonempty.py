"""Check source-level semantics and the four recorded trace summaries."""
from pathlib import Path
import json
root = Path(__file__).resolve().parents[1]
tests = json.loads((root/'Checks/Nonempty.json').read_text())
traces = (root/'Evidence/Nonempty.txt').read_text().splitlines()
assert __debug__ and len(tests) == len(traces) == 4
byname = {case['name']:case for case in tests}
assert set(byname) == {'read0','read1','move0','move1'}
a, b = [byname[k] for k in ('move0','move1')]
assert a['mat']==b['mat'] and len(a['z'])==len(b['z'])
assert [i for i,(x,y) in enumerate(zip(a['z'],b['z'])) if x!=y]==[2]
for case in tests:
    name=case['name']
    tape=list(map(int,case['z']))+[0]*100
    q=pos=0
    for moves in range(5):
        row=case['mat'][q][tape[pos]]
        assert row[0]==row[1]
        if row[0] is None: break
        q,tape[pos],direction=row[0]
        assert direction==1
        pos+=1
    else: raise ValueError('unexpected path')
    assert pos=={'read0':0,'read1':0,'move0':4,'move1':2}[name]
    raw=''
    while tape[pos]:
        raw+=str(tape[pos+1])
        pos+=2
    word=''.join(raw[i+3] for i in range(26,len(raw)-12,13))
    assert raw==case['raw'] and word==name[-1]
    j=case['forecast']
    assert f'{name} raw {raw} output {word} commit {j} flat_from {j} alarm {j+12} through {j+128}' in traces
    print(name,moves,len(raw),word,j)
