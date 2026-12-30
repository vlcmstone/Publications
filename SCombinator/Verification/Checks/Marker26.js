"use strict"
// Run with node Checks/Marker26.js. No trajectory files needed.
const arcs=require("./Arcs.json"), marker="00011101111110111111111011"
const assert=(ok,...args)=>{if(!ok)throw Error(JSON.stringify(args))}
const masks=[0,0]
for(let i=0;i<marker.length;i++)masks[+marker[i]]|=1<<i
const advance=(q,b)=>((q<<1)|1)&masks[+b], hit=q=>!!(q&(1<<25))
const terminal="00001110"+"1111110"+"1".repeat(9)+"0"+"1111110"
assert(marker.length===26 && terminal.indexOf(marker)===1)
function product(distinct){
 const q=[[0,0]],seen=new Set(["0:0"]),ends=new Set(),suffix=new Set()
 let edges=0,bits=0,joins=0
 for(const [v,start] of q){
  const row=distinct?[...new Set(arcs[v].map(JSON.stringify))].map(x=>JSON.parse(x)):arcs[v]
  for(const [to,kind,w] of row){
   edges++;let a=start
   for(const b of w){bits++;a=advance(a,b);assert(!hit(a),v,w)}
   if(kind===2){
    assert(w.length===66);ends.add(w);joins++
    suffix.add(a)
    let z=a,at=[]
    for(let i=0;i<terminal.length;i++){
     z=advance(z,terminal[i]);if(hit(z))at.push(i+1-marker.length)
    }
    assert(at.length===1 && at[0]===1,at)
   }
   const key=to+":"+a
   if(!seen.has(key)){seen.add(key);q.push([to,a])}
  }
 }
 assert(q.length===58 && edges===(distinct?1830:2090) && bits===(distinct?21538:23818))
 assert(ends.size===4 && joins===16)
 return {states:q.length,edges,bits,ends:ends.size,joins,suffixMasks:[...suffix].sort(),premature:0}
}
// Independent suffix test. Each proper nonempty factor occurs on some
// graph walk if both factors of length 25 occur. This is a graph fact only.
function witness(m){
 const q=[[0,""]],seen=new Set(["0:"])
 for(const [v,p] of q)for(const [to,,w] of arcs[v]){
  let s=p+w;if(s.includes(m))return true
  while(!m.startsWith(s))s=s.slice(1)
  const k=to+":"+s
  if(!seen.has(k)){seen.add(k);q.push([to,s])}
 }
 return false
}
assert(!witness(marker)&&witness(marker.slice(1))&&witness(marker.slice(0,-1)))
console.log(JSON.stringify({marker,all:product(false),distinct:product(true),start:1,last:26,delay:27}))
