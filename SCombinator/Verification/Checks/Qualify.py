"""Run from the extracted archive. Requires an unused output directory."""
from pathlib import Path
import tempfile, hashlib, subprocess, shutil, os, re, sys, json
root = Path(__file__).resolve().parents[1]
def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)
need(len(sys.argv)==2 and __debug__, "Usage: python3 Checks/Qualify.py NEW_DIRECTORY")
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=False)
env=dict(os.environ,TZ="UTC",SOURCE_DATE_EPOCH="1798502400",FORCE_SOURCE_DATE="1",
         PYTHONHASHSEED="0",LC_ALL="C",PYTHONUTF8="1")
def run(work, name, *cmd):
    with (out/name).open('wb') as f:
        subprocess.run(cmd,cwd=work,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
files={}
for row in (root/'Manifest.sha256').read_text().splitlines():
    h,k=row.split('  ',1)
    p=root/k
    need(p.resolve().is_relative_to(root) and not Path(k).is_absolute() and '..' not in Path(k).parts and k not in files and digest(p)==h,k)
    files[k]=h
files['Manifest.sha256']=digest(root/'Manifest.sha256')
for tool in ['node','pdflatex','pdfinfo','pdffonts','pdftotext','pdftoppm']:
    need(shutil.which(tool), 'Missing '+tool)
    run(root,tool+'.version',tool,'--version' if tool in ('node','pdflatex') else '-v')
run(root,'python.version',sys.executable,'-c','import sys,reportlab,matplotlib;print(sys.version,reportlab.Version,matplotlib.__version__)')
hashes=[]
for i in ('a','b'):
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for k in files:
            (work/k).parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(root/k,work/k)
        run(work,i+'.verify',sys.executable,'verify.py')
        if i=='a':
            run(work,'review.log',sys.executable,'Checks/Review.py')
        for k,h in files.items():
            need(digest(work/k)==h,k)
        for g in ['generate','generate_memory']:
            run(work,i+'.'+g,sys.executable,'Figures/'+g+'.py')
        for j in range(3):
            run(work,i+str(j)+'.stdout','pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode','Manuscript.tex')
        log=(work/'Manuscript.log').read_text(errors='replace')
        (out/(i+'.log')).write_text(log)
        need(not re.search(r'Overfull|undefined references|multiply defined|destination with the same identifier|Rerun to get|Missing character|LaTeX Warning: (?:Reference|Citation)',log,re.I),'Check '+i+'.log')
        pdf=work/'Manuscript.pdf'
        hashes.append(digest(pdf))
        shutil.copyfile(pdf,out/(i+'.pdf'))
need(hashes[0]==hashes[1],'PDFs differ')
for cmd in ['pdfinfo','pdffonts']:
    run(out,cmd+'.txt',cmd,'a.pdf')
pages=int(re.search(r'^Pages:\s+(\d+)',(out/'pdfinfo.txt').read_text(),re.M)[1])
fonts=(out/'pdffonts.txt').read_text().splitlines()[2:]
need(fonts and all('Type 3' not in f and f.split()[-5]=='yes' for f in fonts),'Inspect fonts')
run(out,'text.log','pdftotext','-layout','a.pdf','pages.txt')
content=(out/'pages.txt').read_text()
need('??' not in content and len(content.split('\f'))>=pages,'Check extracted text')
run(out,'render.log','pdftoppm','-png','-r','144','a.pdf','page')
need(pages>0 and len(list(out.glob('page-*.png')))==pages,'Missing pages')
(out/'checks.json').write_text(json.dumps(dict(manifest=files['Manifest.sha256'],pdf=hashes[0],
    pages=pages,visualInspection='pending',Lean='not run',Wolfram='not run'),indent=2))
print('Automated checks passed. Inspect all rendered pages and warnings.')
