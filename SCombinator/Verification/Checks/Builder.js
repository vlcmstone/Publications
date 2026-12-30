'use strict'
// Tree builder for the parity refinement. Commands are recorded only for checking.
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
  const S=1,L=[0,0],R=[0,0],leaf=[0,1],height=[0,0],hash1=[0,7],hash2=[0,11],dedup=new Map()
  function ap(i,j){
    requireTrue(i>0 && j>0 && i<L.length && j<L.length,'topology')
    const key=i+':'+j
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
  const commands=new Map([[A,[A,[]]],[B,[B,[]]],[G,[G,[]]]]);const op=(h,l)=>l.reduce((t,x,j)=>{let n=install(t,[S,S2,delta(x)]);if(j===l.length-1)commands.set(n,[h,l]);return n},h)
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
  const key=t=>U(dot(S,dot(S,t,S),S)),flag=[key(S),key(U(S2))]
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
  function metric(t) { return {leaves:leaf[t],nodes:2*leaf[t]-1,height:height[t],hash:[hash1[t],hash2[t]]} }
  function profile(t) {
    let n=t,path=0,side=0
    while(n!==S) { path++; side=Math.max(side,path+height[L[n]]); n=R[n] }
    return {added:2*(leaf[t]-1),side,path}
  }
  return {commands,A,B,G,ap,L,R,seed,metric,calls,flag,front,back,digit,marker,p,C,bit,Z,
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
module.exports={constructors,program,channel,requireTrue}
