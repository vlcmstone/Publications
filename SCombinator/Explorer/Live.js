const el=id=>document.getElementById(id);
function leaves(x){return x==='S'?1:leaves(x[0])+leaves(x[1])}
function prepareLiteral(){el('literalOut').textContent='Ready for one literal step.'}
for(const radio of document.querySelectorAll('input[name=tree]'))radio.addEventListener('change',prepareLiteral);
el('literal').onclick=()=>{
  const x=el('x0').checked?'S':el('x1').checked?['S','S']:['S',['S','S']];
  const t=[[['S','S'],'S'],x],result=contract(t);
  const a=leaves(t),b=leaves(result);
  requireTrue(b-a===leaves(x)-1,'leaf count');
  el('literalOut').textContent=printTerm(t)+' → '+printTerm(result)+' · '+a+' → '+b+' leaves · ΔL = '+(b-a)+' · bit '+((b-a)%2);
};
// A single explicit index drives the card, counter, transition and selected bit.
// No elapsed-time catch-up. A hidden tab preserves the current frame.
function timeline(form,name) {
  const controls=form.querySelector('.controls'), frames=[...form.querySelectorAll('.frame')];
  let at=0,auto=false,handle=0;
  function button(caption,action){
    const b=document.createElement('button');
    b.type='button'; b.textContent=caption; b.onclick=action; controls.append(b); return b;
  }
  controls.replaceChildren();
  form.querySelectorAll('input').forEach(n=>n.remove());
  frames.forEach(f=>f.querySelector('.row:last-child label').remove());
  const play=button('Play',()=>go(at,!auto));
  play.className='primary';
  const step=button('Step →',()=>go(at+1,false));
  button('Reset',()=>go(0,false));
  button('End',()=>go(frames.length-1,false));
  button('Restart',()=>go(0,true));
  const status=document.createElement('span');
  status.textContent='Playback is waiting for a visible tab. Step works while paused.';
  status.setAttribute('role','status');
  controls.after(status);
  function schedule(){
    clearTimeout(handle);
    status.hidden=!(auto && document.hidden);
    if(auto && !document.hidden)handle=setTimeout(()=>{if(!document.hidden && auto)go(at+1,true)},1100);
  }
  function go(i,run){
    at=i;
    const final=at===frames.length-1;
    auto=run&&!final;
    frames.forEach((f,j)=>{f.classList.toggle('now',at===j);f.setAttribute('aria-hidden',at!==j)});
    play.textContent=auto?'Pause':at&&!final?'Resume':'Play';
    play.disabled=step.disabled=final;
    schedule();
  }
  document.addEventListener('visibilitychange',schedule);
  window.addEventListener('pagehide',()=>clearTimeout(handle));
  window.addEventListener('pageshow',schedule);
  if(name==='e')el('t100').addEventListener('change',()=>go(0,false));
  go(0,false);
}
for(const id of ['a','e'])timeline(el(id+'play').form,id);
const count=x=>x.toLocaleString('en-US');
let session=null,phase='',timer=0,model=null,tickAt=0;
function ready(task=''){
  phase=task;
  for(const key of ['make','pick','target','race'])el(key).disabled=!!task;
  el('cancel').disabled=task!=='count';
  el('halt').disabled=task!=='race';
  const off=!!task||!session;
  el('one').disabled=off||tickAt>=session.maxSteps;
  el('many').disabled=off||tickAt+16>session.maxSteps;
  el('reach').disabled=off||tickAt>=Number(el('target').value);
}
function report(){
  const t=session.view(),n=tickAt=t.pos;
  let desc=el('pick').value+' · '+count(n)+(n===1?' step · ':' steps · ')+count(t.mass)+' leaves';
  if(n)desc+='\nLast ΔL = '+count(t.delta)+'\n'+t.bits;
  el('machine').textContent=desc;
  el('observe').textContent='Reader q'+t.reader+' · '+(t.sealed?'committed':'uncommitted')+' · '+(t.structural.on?'structural signal':'no structural signal')+' · '+count(t.allocated)+' stored nodes · '+count(t.depth)+' spine arguments';
  ready();
}
function resetLive(){
  session=null;tickAt=0;
  el('machine').textContent='Build a new seed for '+el('pick').value+'.';
  el('observe').textContent='No live calculation yet.';
  ready();
}
function later(action){
  timer=setTimeout(()=>{
    try{action()}catch(e){
      if(phase==='race'){
        model=null;el('events').replaceChildren();el('progress').textContent='Comparison stopped before all checks passed. No result.';ready();
      }else{
        resetLive();el('machine').textContent='Calculation stopped. Rebuild the seed to try again.';
      }
    }
  },8);
}
function compute(goal){
  ready('count');
  function chunk(){
    if(!goal)session=makeLive(el('pick').value);
    const end=Math.min(tickAt+2048,goal);
    while(tickAt<end){session.tick();tickAt++}
    if(tickAt===goal)report();
    else{
      el('machine').textContent=count(tickAt)+' / '+count(goal)+' steps';
      later(chunk);
    }
  }
  el('observe').textContent='Computing…';
  later(chunk);
}
el('pick').onchange=resetLive;
el('target').onchange=()=>ready();
el('make').onclick=()=>{resetLive();compute(0)};
el('one').onclick=()=>compute(tickAt+1);
el('many').onclick=()=>compute(tickAt+16);
el('reach').onclick=()=>compute(Number(el('target').value));
el('cancel').onclick=()=>{
  clearTimeout(timer);
  if(session)report();else resetLive();
};
function compareChunk(){
  if(!model)model=race();
  const t=model.advance(8192);
  el('progress').textContent=count(t.i)+' / '+count(t.limit)+' steps per tape';
  if(t.i<t.limit){later(compareChunk);return}
  model=null;
  for(const e of t.events){
    requireTrue(e.growth&&e.parity&&e.state,'bounded comparison');
    const card=document.createElement('div'),title=document.createElement('strong'),p=document.createElement('p');
    title.textContent=e.a+' → '+e.b;
    p.textContent='Step '+count(e.growth[0])+' · growth '+(Number(e.growth[1])>0?'+':'')+e.growth[1]+' leaves\nStep '+count(e.parity[0])+' · bit '+e.parity[1]+' → '+e.parity[2]+'\nStep '+count(e.state[0])+' · q'+e.state[1]+' → q'+e.state[2];
    card.append(title,p);el('events').append(card);
  }
  el('progress').textContent=count(t.i)+' steps per tape · No emissions. Each card compares the second tape with the first at the same step.';
  ready();
}
el('race').onclick=()=>{
  resetLive();ready('race');el('events').replaceChildren();
  el('progress').textContent='Building three seeds…';later(compareChunk);
};
el('halt').onclick=()=>{
  clearTimeout(timer);model=null;el('progress').textContent='Stopped. No result reported.';ready();
};
document.addEventListener('visibilitychange',()=>{
  if(document.hidden&&phase)el(phase==='race'?'halt':'cancel').click();
});
ready();
function testSquare(){
  const path=(el('l').checked?'L':'')+(el('r').checked?'R':'');
  requireTrue(document.querySelector('samp.p'+path).textContent===illustrate(path),'occurrence check');
  if(path==='LR')requireTrue(illustrate('LR')===illustrate('RL'),'commutation');
}
for(const id of ['l','r'])el(id).addEventListener('change',testSquare);
testSquare();
