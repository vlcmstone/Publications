"use strict"
// No data from simulation runs. Every test starts with the paper's graph.
const graph=require("./Arcs.json"), ok=(x,...why)=>{if(!x)throw Error(JSON.stringify(why))}
const omega="00011101111110111111111011", tails=graph.flat().filter(a=>a[1]===2).map(a=>a[2]).sort().reverse()
ok(tails.length===4 && new Set(tails).size===4 && tails.every(w=>w.length===66))
let B="00001110"
for(let n=1;n<=6;n++) B+="1111110"+"1".repeat(6*n+3)+"0"
function backwards(omit){
 const V=new Set([0])
 for(const v of V)for(const [u,t] of graph[v])if(!omit||t!==2)V.add(u)
 ok(V.size===11)
 // Work from all possible end positions, including internal cuts.
 const pred=graph.map(()=>[[],[],[]])
 for(const [v,row] of graph.entries())for(const [u,t,w] of row){
  if(omit&&t===2)continue
  if(!w.length)pred[u][2].push(v)
  let a=v
  for(let i=0;i<w.length;i++){
   const h=i+1===w.length?u:pred.push([[],[],[]])-1
   pred[h][+w[i]].push(a);a=h
  }
 }
 const all=pred.map((_,i)=>i)
 return s=>{
  let Q=all
  for(let i=s.length-1;i>=0;i--){
   let R=new Set()
   for(let v of Q)for(let p of pred[v][+s[i]])R.add(p)
   for(let v of R)for(let p of pred[v][2])R.add(p)
   if(!R.size)return s.length-i
   Q=R
  }
  return null
 }
}
const absent=backwards(false), weaker=backwards(true)
ok(graph[7].some(e=>e[2].startsWith("0"))&&graph[8].filter(e=>e[1]===2).every(e=>e[0]===7))
let best=tails.map(()=>Infinity),deadlines=[],fast
for(let d=0;d<=27;d++){
 const z=tails.map(w=>w+B.slice(0,d)),cur=z.map(absent)
 best=best.map((x,i)=>Math.min(x,cur[i]??Infinity))
 if(d===2)fast=z.map((w,i)=>w.slice(-cur[i]))
 ok(Math.max(...best)===(d<2?Infinity:d<27?57:26),d,best)
 deadlines.push({d,cur,best})
}
for(let [d,w] of [[2,"47,52,57,57"],[8,"19,52,57,57"],[16,"19,52,22,57"],[27,"19,26,22,26"]])ok(deadlines[d].best.join()===w,d,deadlines[d])
ok(fast.every(w=>absent(w)===w.length)&&absent(omega)===26)
function windows(s,k){return [...new Set(Array.from({length:s.length-k+1},(_,i)=>s.slice(i,i+k)))]}
const coverage=[]
for(const w of tails.filter(w=>w.endsWith("000")))for(const k of [25,26]){
 const t=windows(B,k),a=windows(w.slice(1-k)+B,k)
 const missing=a.filter(v=>weaker(v)!==null)
 ok(t.length===(k===25?60:63)&&a.length===(k===25?84:88)&&missing.join()===(k===25?"":omega))
 coverage.push({end:w.slice(-25),k,terminal:t.length,total:a.length,missing})
}
ok(coverage.length===4)
function next(q,b){
 let s=omega.slice(0,q)+b
 while(!omega.startsWith(s))s=s.slice(1)
 return s.length
}
const delta=Array.from({length:27},(_,q)=>q===4?null:[0,1].map(b=>{
 if(q===26)return 26
 if(q===1&&b===1)return 5
 const a=next(q,b);return a===4?1:a
}))
const Q=new Set([0]),after=new Set()
let traversals=0,letters=0
for(const x of Q)for(const [v,t,w] of graph[Math.floor(x/27)]){
 let q=x%27;traversals++
 for(const b of w){q=delta[q][b];letters++;ok(q!==26)}
 if(t===2)after.add(q)
 Q.add(27*v+q)
}
ok(Q.size===58&&[...after].sort().join()==="0,3")
for(let q of after)for(let i=1;i<=27;i++){q=delta[q][B[i-1]];ok((q===26)===(i===27))}
const accept=s=>[...s].reduce((q,b)=>delta[q][b],0)===26
ok(accept("0"+omega.slice(4))) // total language differs
console.log(JSON.stringify({tails,fast,deadlines,coverage,delta,pairs:Q.size,traversals,letters,after:[...after]}))
