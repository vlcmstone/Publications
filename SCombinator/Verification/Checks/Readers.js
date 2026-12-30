"use strict"
const fs=require("node:fs"),path=require("node:path")
const get=n=>fs.readFileSync(path.join(__dirname,"..",n),"utf8")
const arcs=JSON.parse(get("Checks/Arcs.json"))
const raw=get("WolframLanguage/Fixed50.wl").match(/^SmallTableS=(\{[^;]+\});/m)[1]
const small=JSON.parse(raw.replaceAll("{","[").replaceAll("}","]"))
function check(b,...s){if(!b)throw Error(JSON.stringify(s))}
check(small.length===106)
const patterns=["1110011100110011","0001100011001100"]
const pref=new Set(patterns.flatMap(p=>Array.from({length:17},(_,j)=>p.slice(0,j))))
function scan(p,b){
 let event=p.length===16?(p.at(-1)===b?2:3):0
 p+=b;while(!pref.has(p))p=p.slice(1)
 return [p,event]
}
// mode 0,1,2 counts short probes. 3..51 wait for 49..1 letters. 52 is absorbing.
function step([p,k],b){
 if(k>=3)return [["",Math.min(k+1,52)],k===51?3:0]
 let [q,a]=scan(p,b)
 if(a===2&&k===2)return [["",3],0]
 return [[q,a===3?0:k+(a===2)],a===3?k:0]
}
function walk(full){
 const queue=[[0,"",0,1]],seen=new Set(queue.map(JSON.stringify))
 let edges=0,bits=0,alarm=0
 for(let [v,p,k,x] of queue)for(let [to,type,w] of arcs[v]){
  let s=[p,k],y=x,i=0;edges++
  for(let b of w){
   bits++;i++
   if(!full){let [q,a]=scan(s[0],b);check(a===(i===17?type:0),v,w,i);s[0]=q}
   else{let [q,a]=step(s,b),[e,z]=small[y-1][+b];check(a===e,v,p,k,x,w,i,a,e);s=q;y=z;if(e===3){alarm++;check(i===w.length&&type===2);break}}
  }
  if(s[1]===52)continue
  let t=[to,...s,y],key=JSON.stringify(t)
  if(!seen.has(key)){seen.add(key);queue.push(t)}
 }
 return {states:seen.size,edges,bits,alarm}
}
function separate(w){
 let s=["",0],x=1,p="",events=[]
 for(let i=0;i<w.length;i++){
  let b=w[i],[q,a]=scan(p,b),[u,e]=step(s,b),[r,y]=small[x-1][+b]
  if(a||e||r)events.push([i+1,a,e,r])
  s=u;x=y;p=q
 }
 return events
}
function refine(init,delta){
 let Q=[init],id=new Map([[JSON.stringify(init),0]]),T=[]
 for(let q of Q)T.push(["0","1"].map(b=>{let [v,e]=delta(q,b),key=JSON.stringify(v);if(!id.has(key)){id.set(key,Q.length);Q.push(v)}return [id.get(key),e]}))
 let groups=Q.map(()=>0)
 while(true){let m=new Map(),g=T.map(r=>{let k=r.map(([t,e])=>e+"/"+groups[t]).join(",");if(!m.has(k))m.set(k,m.size);return m.get(k)})
 if(g.every((x,i)=>x===groups[i]))return [Q.length,m.size];groups=g}
}
const separator="0001100011001100011000110011001"
let res={separator,events:separate(separator),pattern:refine(["",0],step),small:refine(1,(x,b)=>small[x-1][+b].slice().reverse()),scan:walk(false),product:walk(true)}
function lift(end){return ([x,r],b)=>{let [e,y]=small[x-1][+b];if(!e||e===3)return [[y,r],e];if(!end)return [[y,r===38?26:r+1],r===29?e:0];if(!r)return [[y,38+9*(e-1)],0];if(r===30||r===39)return [[y,3],r===30?1:2];return [[y,r-1],0]}} 
res.early=refine([1,0],lift(false));res.complete=refine([1,29],lift(true));
check(JSON.stringify(res.events)==="[[17,2,0,0],[31,3,1,0]]")
check(res.product.states===246&&res.product.alarm===16&&res.product.edges===9574&&res.product.bits===105762)
check(res.scan.states===88&&res.scan.edges===3206&&res.scan.bits===35290)
check(res.pattern[1]===147&&res.small[1]===106&&res.early[1]===2832&&res.complete[1]===4524)
// Input evidence from the separate native occurrence test. Check recorded
// increments here, without claiming to contract the underlying trees.
const {plan,tests}=JSON.parse(get("Evidence/Reserve.json"))
res.detour=[]
for(const name of ["id","100"]){
 const t=tests.find(x=>x.name===name)
 const w=t.deltas.map(x=>x%2).join("")
 check(w.length===79&&w===plan.pre+plan.pay&&plan.pre.length===30&&plan.order.length===49)
 check(t.init.leaves+t.deltas.reduce((x,y)=>x+y,0)===t.final.leaves)
 const stem="LRRRRRRLRR"
 const paths=plan.order.map(p=>p.replace(/Y$/,stem.repeat(49)+"LLL").replace(/Z$/,"RRR".repeat(375+10*t.tape.length)+"RRLRR"+stem.repeat(50)+"LLL"))
 check(paths.every((p,i)=>/^[LR]+$/.test(p)&&p.includes("R")&&!paths.some((q,j)=>i!==j&&q.startsWith(p))))
 check(Math.max(...paths.map(p=>p.length))===t.longest)
 const trace=separate(w)
 check(JSON.stringify(trace)==="[[40,2,0,0],[79,0,0,3]]")
 check(JSON.stringify(t.events)==="[[79,3]]")
 res.detour.push({name,trace})
}
console.log(JSON.stringify(res))
