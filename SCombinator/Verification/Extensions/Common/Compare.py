from pathlib import Path
import subprocess, json, sys
here=Path(__file__).resolve().parent
root=here.parents[1]
if not __debug__: raise RuntimeError("Enable assertions")
for name in ['Independent','Test','Mutate','Echo','Port','Join','Small','Literal']:
    args={'Small':['empty','0','1','01','10','00','00100'],'Literal':['small:0','2000000']}.get(name,[])
    s=subprocess.check_output(['node',str(here/(name+'.js')),str(root),*args],cwd=root,text=True)
    obj=[json.loads(line) for line in s.splitlines()] if name in ['Small','Mutate'] else json.loads(s)
    key='Prefix' if name=='Literal' else name
    assert obj==json.loads((here/(key+'.json')).read_text()),name
    print(name,'OK')
