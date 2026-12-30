"use strict";
// Forward factor search adapted from the independent minimum-length audit.
const ok=b=>{if(!b)throw Error('minimum')}
const arcs=JSON.parse(JSON.stringify(require('./Arcs.json')))
const m="00011101111110111111111011",tail=arcs.flat().filter(x=>x[1]===2).map(x=>x[2])
let j="00001110";for(let n=1;n<=6;n++)j+="1111110"+"1".repeat(6*n+3)+"0"
const words=(s,n)=>new Set(Array.from({length:s.length-n+1},(_,i)=>s.slice(i,i+n)))
const reachable=new Set([0]);for(let i of reachable)for(let [u,e] of arcs[i])if(e!==2)reachable.add(u)
console.log("vertices",[...reachable]);ok(reachable.size===11)
const full=arcs.slice();ok(new Set(tail).size===4 && tail.every(w=>w.length===66))
for(let i=0;i<arcs.length;i++)arcs[i]=arcs[i].filter(r=>r[1]!==2)
let edges=arcs.map(()=>[[],[],[]]);
for(let [i,r] of arcs.entries())for(let [t,e,w] of r){
 let v=i;if(!w)edges[i][2].push(t)
 for(let k=0;k<w.length;k++){let u=k===w.length-1?t:edges.push([[],[],[]])-1;edges[v][+w[k]].push(u);v=u}
}
function close(a){let s=new Set(a);for(let i of s)for(let u of edges[i][2])s.add(u);return [...s].sort((a,b)=>a-b)}
let all=edges.map((_,i)=>i);
function step(s,b){return close(s.flatMap(i=>edges[i][b]))}
function bad(w,s=all){for(let i=0;i<w.length;i++){s=step(s,+w[i]);if(!s.length)return i+1}return 0}



for(let n of [25,26]){
 let f=words(j,n),absent=[...f].filter(w=>bad(w))
 console.log(n,f.size,absent);ok(n===25?!absent.length:absent.join()===m)
}

let witnesses=new Set(tail.filter(w=>w.endsWith('000')));ok(witnesses.size===2)
for(let w of witnesses){
 for(let n of [25,26]){
 let f=words(w.slice(1-n)+j,n)
 let missing=[...f].filter(x=>bad(x));console.log(w.slice(-25),n,f.size,missing);ok(n===25?f.size===84&&!missing.length:f.size===88&&missing.join()===m)}}
// Full graph, including short probes. Track the longest prefix suffix.
let seen=new Set([0])
for(let state of seen){
 let i=Math.floor(state/m.length),k=state%m.length
 for(let [t,e,w] of full[i]){
  let z=m.slice(0,k)+w;ok(!z.includes(m))
  let u=m.length-1;while(!z.endsWith(m.slice(0,u)))u--
  seen.add(t*m.length+u)
 }
}
console.log("full product",seen.size);ok(seen.size===58)
