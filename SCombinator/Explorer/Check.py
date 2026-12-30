"""Reproduce the prefix comparison with Node.js. Default uses paired differences.
--full also constructs all leaf counts as integers in three separate runs.
"""
from pathlib import Path
import subprocess as sp,sys
if sys.argv[1:] not in ([],['--full']):raise SystemExit('Check.py [--full]')
full=bool(sys.argv[1:])
src=Path(__file__).with_name('Head.js').read_text(encoding='utf-8')
if full:
    # Only the limits change. A larger run is never selected by the web UI.
    for a,b in [('maxSteps=65536','maxSteps=316065'),
                ('stack.length<131072 && L.length<200000','stack.length<250000 && L.length<400000')]:
        if src.count(a)!=1:raise ValueError('limit mismatch')
        src=src.replace(a,b)
check=r"""
const run=race();
let s;
do{s=run.advance(2048)}while(s.i<s.limit);
const expected=[
 ['110','100',311996,'-24',312005,0,1,7,12],
 ['111','100',311996,'-24',312005,0,1,7,12],
 ['110','111',316056,'24',316065,1,0,12,7]];
for(const [k,e] of s.events.entries()){
  const [a,b,i,d,j,p,r,u,w]=expected[k];
  const sample={a,b,growth:[i,d],parity:[j,p,r],state:[j,u,w]};
  requireTrue(JSON.stringify(e)===JSON.stringify(sample),'paired difference');
  console.log(JSON.stringify(e));
}
requireTrue(s.events.length===3&&s.i===316065,'horizon');
if(full){
  const sim=Object.fromEntries(['110','111','100'].map(t=>[t,makeLive(t)]));
  for(let i=1;i<=s.i;i++){
    const a=sim['110'].tick(),b=sim['111'].tick(),c=sim['100'].tick();
    for(const [k,[x,y]] of [[a,c],[b,c],[a,b]].entries()){
      const e=s.events[k];
      for(const [field,hit] of [['delta',e.growth],['bit',e.parity],['q',e.state]]){
        if(i<hit[0])requireTrue(x[field]===y[field],'earlier difference');
        if(i===hit[0])requireTrue(field==='delta'?String(y.delta-x.delta)===hit[1]:
          x[field]===hit[1]&&y[field]===hit[2],'mismatch');
      }
    }
  }
  for(const instance of Object.values(sim)){
    const a=instance.view();
    requireTrue(!a.structural.on&&!a.sealed&&a.word==='','unexpected output');
  }
  console.log('Full integer comparison passed');
}
"""
sp.run(['node','--single-threaded','--max-old-space-size='+('1120' if full else '160'),'-'],
       input=(src+'\nconst full='+str(full).lower()+';\n'+check).encode('utf-8'),check=True)
