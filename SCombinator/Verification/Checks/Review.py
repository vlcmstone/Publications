"""Finite audit from a clean archive. Does not rebuild Lean or run Wolfram."""
from pathlib import Path
import subprocess as sp, sys, os, json
if not __debug__: raise RuntimeError('Assertions required')
os.chdir(Path(__file__).resolve().parents[1])
def check(*args):
    print('Checking',*args,flush=True)
    sp.run(args,check=True)
py=sys.executable
check(py,'verify.py')
check(py,'Checks/Closing.py')
check(py,'Checks/ReadPaths.py')
check(py,'Checks/Dispatch.py')
check(py,'Checks/PrefixReview.py')
check(py,'Checks/ProofIndex.py','.')
check(py,'Checks/Ancestry.py')
for f in ['Inverse','Cuts','Optimal']:check('node','Checks/'+f+'.js')
for n in 'Identities Columns Controller Decision Frontier Marker26 Minimum Packets Physical Progressive Readers ReplayPairs Reserve Seams Terminal Witness'.split():
    check('node','Checks/'+n+'.js')
for n in ['Checks/CheckWindows.py','Checks/CheckNonempty.py']:
    check(py,n)
old=Path('Extensions/Common')
root=Path('Extensions/Producer')
check('node',str(root/'Check.js'))
assert json.loads(sp.check_output(['node',str(root/'Guards.js')]))==json.loads((root/'Guards.json').read_text()),'guards'
for name,cmd in [('Join',['node',str(old/'Join.js'),str(Path.cwd())]),('Test',['node',str(root/'Test.js')]),('Full',[py,str(root/'Full.py')])]:
    runs=json.loads(sp.check_output(cmd))
    expected='Tests' if name=='Test' else name
    assert runs==json.loads(((old if name=='Join' else root)/(expected+'.json')).read_text()),name
print('Interpreter',len(runs),sum(r['steps'] for r in runs))
check(py,'verify.py')
