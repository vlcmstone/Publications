import os,hashlib,subprocess
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
os.environ['LEAN_PATH']=str(Path.cwd())+os.pathsep+os.environ.get('LEAN_PATH','')
names=[]
for line in Path('Order.tsv').read_text().splitlines()[1:]:
    n,h,_=line.split('\t')
    if hashlib.sha256(Path(n+'.lean').read_bytes()).hexdigest()!=h: raise ValueError(n)
    names.append(n)
for n in names:
    subprocess.run(['lean','-j1','-o',n+'.olean',n+'.lean'],check=True)
