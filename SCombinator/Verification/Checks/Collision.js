"use strict"
const wl=require("node:fs").readFileSync(require("node:path").join(__dirname,"..","WolframLanguage/Fixed50.wl"),"utf8")
const model=require("./Builder.js")
const rr=JSON.parse(wl.match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const table={order:rr.map(r=>r[0]),rows:rr.map(r=>r.slice(1))}
const {L,R,seed}=model.constructors(table)

let p=[0,1]
for(let b of [0,1]){
 const e=[0,b,1],w=model.channel(model.program([[[e,e],[null,null]]]),[]),name=b?'repeat':'zero',N=b?167101666:156054953
 let x=seed(w),q=[],r=0,a=new Uint8Array(65536)
 while(p.length<L.length)p.push(p[L[p.length]]^p[R[p.length]])
 const par=u=>typeof u==="number"?p[u]:u.p
 for(let i=1;i<=N;i++){
 while(x!==1){if(typeof x==='number'){q.push(R[x]);x=L[x]}else{q.push(x.r);x=x.l}}
 if(q.length<3)throw Error('short stack')
 const f=q.pop(),g=q.pop(),z=q.pop()
 if(q.length>220)q=q.slice(-75)
 let c=1-par(z);a[i&65535]=c;r=((r<<1)|c)&131071
 if(i>=53738&&(r===0b11100111001100110||r===0b00011000110011001)&&a[(i-1698)&65535]===c&&a[(i-49537)&65535]===c&&a[(i-51395)&65535]===c){
 if(i!==N||(c^a[(i-53737)&65535])!==b)throw Error('wrong date')
 }else if(i===N)throw Error('no data')
 q.push({l:g,r:z,p:par(g)^par(z)},z);x=f
 }
 const buf=Array.from({length:53738},(_,k)=>a[(N-53737+k)&65535]).join('')
 if(buf!==require('fs').readFileSync(__dirname+'/../Evidence/Windows/window-'+name+'-'+N+'.txt','utf8').trim())throw Error('buffer')
 console.log(name,w.join(''),N,buf[0])
}
