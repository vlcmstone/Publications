from pathlib import Path
import json, hashlib, os
os.chdir(Path(__file__).resolve().parent)
if not __debug__: raise RuntimeError('Assertions required')
seen=set()
base=Path.cwd()
for row in Path('Manifest.sha256').read_text().splitlines():
    h,p=row.split('  ',1)
    f=Path(p)
    assert p not in seen and not f.is_absolute() and '..' not in f.parts and f.as_posix()==p and f.resolve().is_relative_to(base),p
    assert not f.is_symlink() and f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest()==h,p
    seen.add(p)
required={'Lean/Order.tsv','Checks/ProofMap.py','Extensions/Reader/ArticleOrder.tsv','Extensions/Interpreter/Order.tsv','Extensions/Interpreter/ArticleCentral.lean'}
assert required<=seen and 'Manifest.sha256' not in seen
# Ignore generated outputs, but require every distributed source in these folders.
for folder in ('Lean','Extensions/Interpreter','Extensions/Reader'):
    assert all(f.as_posix() in seen for f in Path(folder).glob('*.lean'))
read=lambda n:json.loads(Path('Evidence/'+n+'.json').read_text())
assert len(read('Seven')['axioms'])==7
assert len(Path('Lean/Order.tsv').read_text().splitlines())==937
assert len(Path('Evidence/Dependencies.tsv').read_text().splitlines())==16816
for n,word,j,e in [('110','0',8222770291,8182782760),('111','1',8255904263,8215916325)]:
    if n not in read('Status')['complete']: continue
    a=read('Native'+n)['jobs'][0]
    assert (a['word'],a['first'],a['through'],a['emitted'])==(word,j,j+128,e)
    t,h=0,None
    for b in a['segments']:
        assert b['offset']==t and b['end']>t and b['prior']==h
        t,h=b['end'],b.get('sha256')
        assert b['state'][1]==t
        if t<j: assert b['state'][2:5]==[-1]*3 and len(h)==64
    assert t==j+128 and b['state'][2:5]==[j]*3 and b['state'][7]==e
print('Recorded files and segment continuity verified')
