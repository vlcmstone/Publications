'use strict';
/* Program + input are compiled locally. No recorded prefix enters this machine. */
function requireTrue(p,why) { if (!p) throw new Error(why) }
function constructors(table) {
  const {order,rows}=table
  const reps=(x,n)=>Array(n).fill(x)
  const five=[0,1,2,3,4], phases=new Set(rows.map(i=>i[0]))
  const offsets={}
  for (const q of phases) {
    const v=[0]
    for (const j of five) {
      const push=rows.some(i=>i[2].some(([z,a])=>z===q && [0,1].includes(a[j])))
      v.push(v[j]+(push?7:2))
    }
    offsets[q]=v
  }
  offsets.end=[0,2,4,6,8,10]
  const S=1,L=[0,0],R=[0,0],leaf=[0n,1n],height=[0,0],hash1=[0,7],hash2=[0,11],dedup=new Map()
  function ap(i,j){
    requireTrue(i>0 && j>0 && i<L.length && j<L.length,'topology')
    const key = i+':'+j
    if(dedup.has(key)) return dedup.get(key)
    const n=L.length
    L.push(i); R.push(j)
    leaf.push(leaf[i]+leaf[j]); height.push(1+Math.max(height[i],height[j]))
    hash1.push((43+1009*hash1[i]+104729*hash1[j])%2147483647)
    hash2.push((193+8191*hash2[i]+524287*hash2[j])%2147483629)
    dedup.set(key,n)
    return n
  }
  const dot=(...xs)=>xs.reduce(ap),U=t=>ap(S,t),delta=t=>U(U(U(t)))
  const install=(h,l)=>l.reduceRight((t,x)=>ap(U(U(t)),x),h)
  const S2=U(S),F=ap(S2,S),W=delta(S),A=dot(S,F,S2),base=dot(S,dot(S,S2,S),S)
  const B=install(base,[W]),G=install(base,[U(F)])
  const op=(h,l)=>l.reduce((t,x)=>install(t,[S,S2,delta(x)]),h)
  function mass(x,n) {
    if (n<2) return reps(x,n)
    if (n%2===0) return mass(x,n-1).concat(x)
    return [op(x,mass(x,n>>1))]
  }
  const aa=n=>reps(A,n),bb=n=>reps(B,n),opA=(...xs)=>op(A,xs),opB=(...xs)=>op(B,xs)
  const zero=[opB(opB(B),G,A),...aa(3),opA(opA(opB(B)),G,A),...aa(5)]
  const one=[opA(opB(G,B)),...aa(4),opA(opB(opB(B)),G,opA(A)),...aa(4)]
  const digit=[zero,one],em=[op(A,[A,opA(A,A),...zero]),op(A,[opA(A,A),B,A,...one])]
  function packets(phase,dest,edits,initial){
    const off=offsets[dest], plan=[]
    let gap=0
    for (const [pos,[q,j,,rank]] of rows.entries()){
      if(q!==dest){gap++; continue}
      const h=rows.length-1-pos+off[j], r=[1,3,6,8][rank]
      plan.push({gap,front:[op(B,[...mass(B,h),G,...bb(r),G,B])],pre:h+1,post:r+1,rear:0})
      gap=0
    }
    for (const j of five) {
      const move=edits[j], push=move===0||move===1
      const pre=off[5]-off[j]+(initial?[0,18,0,0,9][j]:rows.length+offsets[phase][j])
      const s=push?6:1,post=move===-2?11:move===-1?6:1
      const lead=op(B,[...mass(B,pre+s),G,...bb(post),push?em[move]:opA(A)])
      plan.push({gap,front:[lead,...bb(s)],pre,post,rear:off[j+1]-off[j]-1-s})
      gap=0
    }
    return plan
  }
  function writer(phase,[dest,edits]){
    const v=packets(phase,dest,edits,false),left=[],right=[]
    for(const [i,p] of v.entries()){
      const incoming=i?Math.min(v[i-1].pre-1,p.pre):0
      const outgoing=Math.min(p.pre-1,v[i+1]?.pre||0)
      const extra=Math.min(Math.max(p.gap-1,0),p.pre-incoming),n=p.pre-incoming-extra
      left.push(...(i?aa(n):mass(A,n)),...aa(p.post))
      right.push(...(extra?[op(A,mass(A,extra)),...aa(p.gap-1-extra)]:aa(p.gap)),
                 ...p.front,op(A,mass(A,outgoing)),...aa(p.pre-1-outgoing+p.post+p.rear))
    }
    return op(A,left.concat(right))
  }
  function tile(h,s,k) {
    return [op(B,[...mass(B,h+s+1),G,B,op(A,aa(s))]),...bb(s),...aa(h+1+k-s)]
  }
  const ending=k=>[...tile(1,1,2),...tile(2,0,3),...tile(2+k,2,3)]
  const start=packets(null,'load',[],true)
  const opening=start.flatMap(p=>[...aa(p.gap),...p.front,...aa(p.pre+p.post+p.rear)])
  const front=[...opening,A,...tile(1,0,2),...tile(2,1,3),...tile(3,2,3),A,...ending(1),A]
  const back=[...ending(0),A]
  const key = t=>U(dot(S,dot(S,t,S),S)),flag=[key(S),key(U(S2))]
  const marker=i=>key(aa(25+i).reduce(t=>U(t),S))
  let p=dot(F,S,F,F,flag[0])
  const calls=[]
  for(let i=rows.length-1;i>=0;i--){
    const [phase,,edges,,note,probe]=rows[i],tag=order[i]
    const q=probe?Array.from(probe===2?'001101111':'0011011111')
      .reduceRight((z,b)=>b==='0'?dot(S,z,S2):ap(U(U(z)),F),A):op(B,[...mass(B,i-1),G,B])
    const w=edges.map(e=>writer(phase,e))
    let h=w.length===0?A:w.length===1?w[0]:dot(S,...w)
    if([8,37,38,39,40,47,48,50].includes(tag)) h=dot(S,h,marker(tag))
    if(note!==2) h=dot(S,h,flag[note])
    const save=dot(S,U(S2),U(U(install(p,[S2]))))
    p=install(q,[S,save,S2,S,ap(W,U(U(h)))])
    calls.unshift({tag,p,h,q,w})
  }
  const d=U(ap(W,S)),foot=ap(d,U(ap(U(ap(S2,p)),d)))
  const fill=(cells,x)=>cells.reduceRight((t,a)=>ap(delta(a),ap(S2,U(t))),x)
  const outer=dot(S,install(A,[ap(S2,U(p))]),marker(0))
  const C=t=>ap(outer,ap(S2,fill(front,t))),Z=fill(back,foot)
  const bit=(b,t)=>fill(digit[b],t)
  const seed=w=>C(w.reduceRight((t,b)=>bit(b,t),Z))
  // On the rightmost spine, height(context[x]) = max(side, path + height(x)).
  function metric(t) { requireTrue(2n*leaf[t]<=9007199254740991n,"seed bound");return {leaves:Number(leaf[t]),nodes:Number(2n*leaf[t]-1n),height:height[t],hash:[hash1[t],hash2[t]]} }
  function profile(t) {
    let n=t,path=0,side=0
    while(n!==S) { path++; side=Math.max(side,path+height[L[n]]); n=R[n] }
    return {added:Number(2n*(leaf[t]-1n)),side,path}
  }
  return {ap,L,R,leaf,seed,metric,calls,flag,front,back,digit,marker,p,C,bit,Z,
          constants:{lines:rows.length,writers:calls.reduce((n,a)=>n+a.w.length,0),
            opening:opening.length,reserves:start.slice(-5).map(x=>[x.pre-1,x.rear]),
            front:front.length,back:back.length,controller:metric(p),bottom:metric(Z),
            C:profile(C(S)),blocks:[0,1].map(b=>profile(bit(b,S))),empty:metric(seed([]))}}
}
function program(machine) {
  const u=[]
  for (const row of machine) for (const column of row) for(const entry of column) {
    if(entry!==null) {
      const [q,w,d]=entry
      requireTrue(Number.isInteger(q)&&q>=0&&q<machine.length&&[0,1].includes(w)&&[0,1].includes(d),'program')
      u.push(0,w,0,d)
      const digits=[]
      for(let i=q;i;i=Math.floor(i/2)) digits.unshift(0,i%2)
      u.push(...digits)
    }
    u.push(1)
  }
  requireTrue(machine.length>0&&machine.every(r=>r.length===2&&r.every(c=>c.length===2&&c.every(t=>t===null||t.length===3))),'arity')
  return u
}
function channel(p,z){return p.flatMap(b=>[1,b]).concat(0,z)}
const lines={"order":[0,64,66,67,51,52,11,12,13,14,15,20,21,28,29,10,17,18,6,7,8,30,31,32,62,33,63,35,36,37,38,39,40,43,44,42,45,46,47,48,50,53,54,55,56,57,58,59,60,61],"rows":[[null,0,[],0,2,3],["load",1,[["restore",[null,-1,null,null,null]]],1,2,0],["load",1,[["load",[0,-2,null,null,null]]],3,2,0],["load",1,[["load",[1,-2,null,null,null]]],0,2,0],["restore",0,[["restore",[-1,null,null,null,0]]],1,2,0],["restore",0,[["restore",[-1,null,null,null,1]]],2,2,0],["dec",3,[["dec",[0,null,null,-1,null]]],1,2,0],["dec",3,[["clear",[null,null,null,-1,null]]],2,2,0],["clear",4,[["undo",[null,null,null,0,null]]],0,2,0],["undo",0,[["undo",[-1,null,null,1,null]]],1,2,0],["undo",0,[["skip",[null,null,null,null,null]]],0,2,0],["skip",4,[["sb",[0,null,null,null,-1]]],1,2,0],["skip",4,[["dec",[1,null,null,null,-1]]],0,2,0],["sb",4,[["skip",[0,null,null,null,-1]]],1,2,0],["sb",4,[["skip",[1,null,null,null,-1]]],0,2,0],["dec",3,[["flush",[null,null,null,null,null]]],0,2,0],["flush",0,[["flush",[-1,null,null,null,null]]],1,2,0],["flush",0,[["choose",[null,null,null,null,null]]],0,2,0],["scan",1,[["fork",[null,null,null,0,null]]],1,2,0],["scan",4,[["fork",[null,null,null,1,null]]],0,2,0],["fork",4,[["dec",[null,null,null,0,null]],["dec",[null,null,null,1,null]]],0,2,0],["choose",4,[["write",[0,null,null,null,-1]]],1,2,0],["choose",4,[["more",[1,null,null,null,-1]]],0,2,0],["drop0",1,[["dir0",[0,-1,null,null,-1]]],2,2,0],["drop1",1,[["dir1",[0,-1,null,null,-1]]],2,2,0],["drop0",1,[["dir0",[0,null,null,null,-1]]],0,2,0],["drop1",1,[["dir1",[0,null,null,null,-1]]],0,2,0],["write",4,[["drop0",[0,null,null,null,-1]]],1,2,0],["write",4,[["drop1",[1,null,null,null,-1]]],0,2,0],["dir0",4,[["prev",[0,0,null,null,-1]]],1,2,0],["dir0",4,[["pairs",[1,null,0,null,-1]]],0,2,0],["dir1",4,[["prev",[0,1,null,null,-1]]],1,2,0],["dir1",4,[["pairs",[1,null,1,null,-1]]],0,2,0],["prev",2,[["pairs",[null,0,-1,null,null]]],1,2,0],["prev",2,[["pairs",[null,1,-1,null,null]]],2,2,0],["prev",2,[["pairs",[null,0,null,null,null]]],0,2,0],["pairs",4,[["bit",[0,null,null,null,-1]]],1,2,0],["pairs",4,[["restore",[1,null,null,null,-1]]],0,2,0],["bit",4,[["pairs",[0,null,null,0,-1]]],1,2,0],["bit",4,[["pairs",[1,null,null,1,-1]]],0,2,0],["restore",0,[["scan",[null,null,null,null,null]]],0,2,0],["more",1,[["end",[null,null,null,null,null]]],1,2,0],["more",4,[["emit",[null,-1,null,null,null]]],0,2,0],["emit",1,[["emit+",[null,null,null,null,null]]],2,2,0],[null,0,[],0,2,2],["emit",1,[["end",[null,null,null,null,null]]],0,0,0],["emit+",1,[["more",[null,-1,null,null,null]]],1,0,0],[null,0,[],0,2,2],["emit+",4,[["more",[null,-1,null,null,null]]],0,1,0],[null,0,[],0,2,2]]};
const alphabet=[[[0,3],[0,2]],[[0,3],[0,4]],[[0,5],[0,2]],[[0,3],[0,6]],[[0,7],[0,2]],[[0,8],[0,6]],[[0,7],[0,9]],[[0,10],[0,2]],[[0,3],[0,11]],[[0,7],[0,12]],[[0,13],[0,6]],[[0,3],[0,14]],[[0,15],[0,2]],[[0,3],[0,16]],[[0,17],[0,2]],[[0,18],[0,6]],[[0,7],[0,19]],[[0,20],[0,2]],[[0,3],[0,21]],[[0,7],[0,22]],[[0,23],[0,6]],[[0,3],[0,24]],[[0,25],[0,2]],[[0,26],[0,16]],[[0,17],[0,27]],[[0,28],[0,2]],[[0,3],[0,29]],[[0,7],[0,30]],[[0,30],[0,6]],[[0,32],[0,31]],[[0,1],[0,33]],[[0,33],[0,1]],[[0,34],[0,35]],[[0,36],[0,33]],[[0,34],[0,37]],[[0,38],[0,33]],[[0,39],[0,37]],[[0,38],[0,40]],[[0,41],[0,33]],[[0,34],[0,42]],[[0,38],[0,43]],[[0,44],[0,37]],[[0,34],[0,45]],[[0,46],[0,33]],[[0,34],[0,47]],[[0,48],[0,33]],[[0,49],[0,37]],[[0,38],[0,50]],[[0,51],[0,33]],[[0,34],[0,52]],[[0,38],[0,53]],[[0,54],[0,37]],[[0,34],[0,55]],[[0,56],[0,33]],[[0,57],[0,47]],[[0,48],[0,58]],[[0,59],[0,33]],[[0,34],[0,60]],[[0,38],[0,61]],[[0,61],[0,37]],[[0,63],[0,62]],[[1,1],[0,64]],[[0,64],[1,1]],[[0,65],[0,66]],[[0,67],[0,64]],[[0,65],[0,68]],[[0,69],[0,64]],[[0,70],[0,68]],[[0,69],[0,71]],[[0,72],[0,64]],[[0,65],[0,73]],[[0,69],[0,74]],[[0,75],[0,68]],[[0,65],[0,76]],[[0,77],[0,64]],[[0,65],[0,78]],[[0,79],[0,64]],[[0,80],[0,68]],[[0,69],[0,81]],[[0,82],[0,64]],[[0,65],[0,83]],[[0,69],[0,84]],[[0,85],[0,68]],[[0,65],[0,86]],[[0,87],[0,64]],[[0,88],[0,78]],[[0,79],[0,89]],[[0,90],[0,64]],[[0,65],[0,91]],[[0,69],[0,92]],[[0,92],[0,68]],[[0,94],[0,93]],[[2,1],[0,95]],[[0,95],[2,1]],[[0,96],[0,95]],[[0,97],[0,95]],[[0,97],[0,98]],[[0,97],[0,99]],[[0,101],[0,100]],[[0,97],[0,102]],[[0,101],[0,103]],[[0,99],[3,104]],[[0,105],[0,101]],[[0,104],[0,104]],[[0,106],[0,99]],[[3,104],[0,103]]];
const allowed=['110','111','100'];
const choices=[[null,[1,0,0]],[[1,0,1],null]].map(row=>row.map(x=>[x,x]));
function makeLive(name){
  requireTrue(allowed.includes(name),'input');
  const enc=program(choices), wire=channel(enc,Array.from(name,Number));
  const alg=constructors(lines),{L,R,ap,flag,leaf}=alg;
  const root=alg.seed(wire), metric=alg.metric(root);
  requireTrue(L.length<100000 && metric.leaves===679547 && metric.height===6357,'seed');
  const stack=[];
  function spine(t){while(t!==1){stack.push(R[t]);t=L[t]}}
  spine(root);
  let mass=leaf[root], delta=0n, pos=0, suffix='', q=1, rough='', sealed=false;
  const maxSteps=65536;
  function read(){
    let on=false,word='';
    for(let i=0;i<stack.length;i++){
      const u=stack[i];
      if(i+2<stack.length && u===flag[0])on=true;
      if(u===1)continue;
      const b=flag.indexOf(L[u]);
      if(b<0)continue;
      const h=L[R[R[u]]];
      if(h>1&&L[h]===1&&R[h]>1)word+=b;
    }
    return {on,word};
  }
  // The transducer receives one parity at a time. Never feed it a mass or a term.
  function feed(bit){
    if(sealed)return;
    const [out,next]=alphabet[q-1][bit];
    q=next;
    if(out===3)sealed=true;
    else if(out>0)rough+=String(out-1);
  }
  function tick(){
    requireTrue(pos<maxSteps && stack.length>=3 && stack.length<131072 && L.length<200000,'limit');
    const f=stack.pop(),g=stack.pop(),x=stack.pop();
    stack.push(ap(g,x),x);spine(f);
    delta=leaf[x]-1n;
    mass+=delta;
    const bit=Number(delta&1n);
    feed(bit);
    suffix=(suffix+bit).slice(-64);
    ++pos;
    return {delta,bit,q};
  }
  function view(){
    let actual=1n;
    for(const y of stack)actual+=leaf[y];
    requireTrue(actual===mass,'growth law');
    return {mass,delta,pos,bits:suffix,structural:read(),reader:q,word:rough,sealed,
      height:metric.height,hash:metric.hash.join(' / '),wire:wire.join(''),nodes:metric.nodes,
      next:leaf[stack[stack.length-3]],depth:stack.length,allocated:L.length-1};
  }
  return {tick,view,maxSteps};
}
const u=[[['S','S'],'S'],'S'];
function printTerm(t,right=false){
  if(t==='S')return 'S';
  const s=printTerm(t[0])+' '+printTerm(t[1],true);
  return right?'('+s+')':s;
}
function contract(t){
  const [[op,g],x]=t,[s,f]=op;
  requireTrue(s==='S','redex');
  return [[f,x],[g,x]];
}
function illustrate(order){
  requireTrue(['','L','R','LR','RL'].includes(order),'path');
  let tree=[['S',u],u];
  for(const side of order)tree=side==='L'?[['S',contract(tree[0][1])],tree[1]]:[tree[0],contract(tree[1])];
  return printTerm(tree);
}

// Compare exact leaf differences, without materialising either very large integer.
// Serial i names the new application g x made on move i, separately in each run.
// Equal serials allow us to subtract child counts recursively. A comparison that
// loses this alignment has no numeric claim (the parity calculation is independent).
function race(){
  const limit=316065, pool=constructors(lines), enc=program(choices);
  const names=['110','111','100'];
  const roots=names.map(n=>pool.seed(channel(enc,Array.from(n,Number))));
  const base=pool.L.length;
  requireTrue(base<100000 && roots.every(t=>pool.leaf[t]===679547n),'roots');
  function turn(root){
    const l=new Uint32Array(base+limit),r=new Uint32Array(base+limit),p=new Uint8Array(base+limit);
    const stack=new Uint32Array(250000);
    l.set(pool.L);r.set(pool.R);
    for(let i=1;i<base;i++)p[i]=Number(pool.leaf[i]&1n);
    let head=root, top=0, q=1;
    return function(i){
      while(head!==1){
        requireTrue(head>1 && top<stack.length-1,'spine bound');
        stack[top++]=r[head];head=l[head];
      }
      requireTrue(top>=3,'incomplete head');
      const f=stack[--top],g=stack[--top],x=stack[--top], y=base+i-1;
      l[y]=g;r[y]=x;p[y]=p[g]^p[x];
      stack[top++]=y;stack[top++]=x;head=f;
      const bit=p[x]^1;
      const pair=alphabet[q-1][bit];
      requireTrue(pair[0]===0,'not silent');
      q=pair[1];
      return {x,g,bit,q};
    };
  }
  const sims=roots.map(turn);
  function trial(a,b){
    const known=new Uint8Array(limit);
    const unusual=new Map();
    const log={a:names[a],b:names[b],growth:null,parity:null,state:null};
    function minus(left,right){
      if(left<base && right<base)return pool.leaf[right]-pool.leaf[left];
      if(left!==right||left<base||!known[left-base])return null;
      return unusual.get(left-base)||0n;
    }
    function check(i,c){
      const u=c[a],v=c[b];
      if(!log.growth){
        const d=minus(u.x,v.x);
        requireTrue(d!==null,'unmatched argument at '+i);
        if(d!==0n)log.growth=[i,String(d)];
        const h=minus(u.g,v.g);
        if(h!==null){
          known[i-1]=1;
          if(h+d!==0n)unusual.set(i-1,h+d);
        }
      }
      if(!log.parity && u.bit!==v.bit)log.parity=[i,u.bit,v.bit];
      if(!log.state && u.q!==v.q)log.state=[i,u.q,v.q];
    }
    return {log,check};
  }
  const tests=[trial(0,2),trial(1,2),trial(0,1)];
  let i=0;
  function advance(n){
    requireTrue(Number.isInteger(n) && n>0 && n<=8192,'batch');
    const end=Math.min(i+n,limit);
    while(i<end){
      i++;
      const results=[sims[0](i),sims[1](i),sims[2](i)];
      for(const test of tests)test.check(i,results);
    }
    return {i,limit,events:tests.map(t=>t.log)};
  }
  return {advance};
}
