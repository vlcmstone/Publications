"""Run from an extracted tree. Return 2 for missing runtime, 1 for failed checks."""
import sys, shutil, subprocess
from pathlib import Path
base=Path(__file__).resolve().parents[1]
print('NOT RUN here: kernel, Nanoda, native Wolfram, full binary suite, long S traces, TeX',flush=True)
if sys.version_info<(3,10) or not shutil.which('node'):
    print('MISSING: Python >=3.10 and Node.js required')
    sys.exit(2)
for script in ['verify.py','Checks/ProofIndex.py','Checks/Ancestry.py','Checks/CheckWindows.py','Checks/Columns.js','Checks/Inverse.js','Extensions/Producer/Check.js']:
    args=[sys.executable if script.endswith('.py') else 'node',script]
    if script.endswith('ProofIndex.py'):args.append('.')
    if subprocess.run(args,cwd=base).returncode:
        print('FAILED',script)
        sys.exit(1)
    print('PASS',script,flush=True)
