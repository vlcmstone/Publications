"use strict"
const wl=require("node:fs").readFileSync(require("node:path").join(__dirname,"..","WolframLanguage/Fixed50.wl"),"utf8")
const model=require("./Builder.js")
const rr=JSON.parse(wl.match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const table={order:rr.map(r=>r[0]),rows:rr.map(r=>r.slice(1))}
const ok=b=>{if(!b)throw Error('assert')}
const {L,R,seed,calls,commands,A,B,G,p:root}=model.constructors(table)
let P=[0,1];for(let i=2;i<L.length;i++)P.push(P[L[i]]^P[R[i]])
const atom=p=>({p}),S=atom(1),ap=(x,...l)=>l.reduce((a,b)=>({l:a,r:b,p:a.p^b.p}),x)
const T=ap(S,S),F=ap(T,S),O=x=>ap(S,x),W=O(O(T)),d=x=>O(ap(W,x)),e=x=>O(ap(S,F,x)),t=x=>ap(T,x),s=x=>O(t(x)),rho=(p,z)=>ap(S,ap(s(p),d(S)),d(z))
const I=(k,w)=>w.reduceRight((x,b)=>ap(O(O(x)),b),k)
const V=(x,r)=>ap(r,ap(t(O(x)),r)),cell=(h,x)=>ap(O(O(O(h))),t(O(x))),save=q=>ap(S,O(T),O(O(I(q,[T])))),Y=(q,x)=>ap(save(q),s(x)),K=(h,y)=>ap(W,O(O(h)),s(y)),ret=(y,r)=>ap(s(y),r),cap=p=>ap(d(S),O(ap(s(p),d(S))))
const mem=[null,S],get=i=>mem[i]??(mem[i]=ap(get(L[i]),get(R[i])))
function word(x,n){
 let q=[],w=""
 for(let i=0;i<n;i++){
 while(x.l){q.push(x.r);x=x.l}
 ok(x===S&&q.length>=3);let f=q.pop(),g=q.pop(),z=q.pop();w+=1^z.p;q.push(ap(g,z),z);x=f
 }
 return w
}
// A node encodes request kind, carrier parity and parameter parity.

for(let y of [0,1])for(let u of [0,1])for(let e of [0,1]){
 let a=ret(atom(y),rho(get(root),atom(u))),v=atom(1-e)
 let w=word(ap(a,t(v)),43)
 ok(w.slice(16)===word(ap(get(root),t(v)),27))
 console.log(e,w.slice(-17))
 ok(w.slice(-17)===(e?"11100111001100110":"00011000110011001"))
 ok(+w.at(-1)===1-e)
}