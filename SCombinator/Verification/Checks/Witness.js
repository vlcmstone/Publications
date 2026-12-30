"use strict"
const wl=require("node:fs").readFileSync(require("node:path").join(__dirname,"..","WolframLanguage/Fixed50.wl"),"utf8")
const model=require("./Builder.js")
const rr=JSON.parse(wl.match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const table={order:rr.map(r=>r[0]),rows:rr.map(r=>r.slice(1))}
const {L,R,seed}=model.constructors(table)
let str='00001110';for(let i=1;i<=6;i++)str+='1111110'+'1'.repeat(6*i+3)+'0'
let p=[0,1],hits=new Map()
function test(tape,N,tail){
 let w=model.channel(model.program([[[null,null],[null,null]]]),tape)
 let x=seed(w),q=[];while(p.length<L.length)p.push(p[L[p.length]]^p[R[p.length]])
 if(w.join('')!=='1111111101')throw Error('channel')
 let r=0,par=u=>typeof u==="number"?p[u]:u.p
 for(let i=0;i<=N;i++){
 while(x!==1){if(typeof x==='number'){q.push(R[x]);x=L[x]}else{q.push(x.r);x=x.l}}
 if(q.length<3)throw Error('stack')
 let f=q.pop(),g=q.pop(),z=q.pop()
 if(z===1){if(i!==N||r!==parseInt(tail,2))throw Error('unexpected cut');console.log(w.join(''),i,tail);return}
 // Omit old trailing operands only. Underflow is fatal.
 if(q.length>220)q=q.slice(-75)
 r=(2*r+1-par(z))&33554431
 if(i+1===57777 && (r&1023)!==parseInt('0001110111',2))throw Error('prefix')
 if(i>=10&&!hits.has(r&2047))hits.set(r&2047,[w.join(''),i+1])
 q.push({l:g,r:z,p:par(g)^par(z)},z);x=f
 }
 throw Error('missing flat')
}

// A single legal input supplies every occurrence used in the lower bound.
const tail='1111111010000011110001000',mu='00011101111'
test([1],129304259,tail)
const z=tail.slice(-10)+str,C=new Set()
for(let i=0;i+11<=z.length;i++)C.add(z.slice(i,i+11))
const dates=require('../Evidence/WindowPositions.json')
if(hits.size!==1197 || C.size!==31 || !C.has(mu) ||
   hits.has(parseInt(mu,2)) || Object.keys(dates).length!==30)throw Error('counts')
for(const x of C)if(x!==mu){
 const h=hits.get(parseInt(x,2))
 if(!h || dates[x]!==h[1])throw Error('occurrence '+x)
}
if(Math.max(...Object.values(dates))!==32597178)throw Error('last witness')
console.log('windows',hits.size,C.size,'only survivor',mu)
