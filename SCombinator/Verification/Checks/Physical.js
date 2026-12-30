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
const E=new Map(),add=(i,u,w)=>{if(!E.has(i))E.set(i,new Map);E.get(i).set(u+' '+w,[u,w])}
const bits=[atom(0),atom(1)],p=atom(P[root]),Rqs=[t,d,e,z=>rho(p,z)],node=(i,x,z)=>''+i+x.p+z.p
const ctrl=(i,x)=>'l'+i+'.'+x.p
const put=(k,h)=>I(k,[S,T,O(O(O(h)))])
function cmd(start,w,id,u,kind){
 let i=[A,B,G].indexOf(id),b=word(ap(get(id),u),[3,25,22][i]),v=word(ap(put(atom(0),atom(0)),u),6)
 if(kind)add(start,kind+node(i,u,u),w+b)
 let mid='put'+i+u.p
 add(start,mid,w+v);add(mid,mid,v);add(mid,'C'+node(i,u,u),b)
}
for(let z of bits)for(let x of bits)for(let y of bits)for(let [i,fn] of Rqs.entries()){
 let r=fn(z)
 for(let [j,f] of Rqs.slice(0,3).entries()){
 let a=V(x,f(y)),b=[i===0||i===3?x:y,i===0||i===3?y:x,y][j],n=[[9,11,10,11],[7,18,17,9],[6,15,13,8]][j][i]
 let w=word(ap(a,r),n)
 if(i===3){if(j===0)add('start'+node(i,a,z),node(i,b,z),w)}else for(let k of ['','V'+j])add(k+node(i,a,z),node(i,b,z),w)
 }
 if(i!==3)for(let id of [A,B,G]){
 let h=atom(P[id]),c=cell(h,x)
 let key='C'+node(i,c,z)
 add(node(i,c,z),key,'')
 cmd(key,word(ap(c,r),3),id,atom(V(x,r).p),'V'+i)
 }
 if(i===1||i===2){
 for(let [a,b,n] of [[Y(y,x),x,13-i],[K(y,x),x,13-i],[ret(x,t(y)),x,9-i],[ret(x,rho(p,y)),x,9-i]]){
 add(node(i,a,z),node(i,b,z),word(ap(a,r),n))
 }
 if(i===1)add(node(i,cap(p),z),'start'+node(3,z,z),word(ap(cap(p),r),14))
 }
}
ok(P[root]===0&&[...commands.keys()].every(id=>P[id]===0))
for(let c of calls)if(c.w.length){
 let [base,items]=commands.get(c.q)
 ok(base===B&&items.at(-1)===B&&items.at(-2)===G)
 for(let id of c.w){
 let [a,l]=commands.get(id);ok(a===A&&l.length>0)
 // Open evaluation. No argument under the opaque bottom can be inspected.
 for(let u of bits){
 let v=ap(get(id),u),q=[]
 for(;;){
 while(v.l){q.push(v.r);v=v.l}
 if(v===u)break
 ok(v===S&&q.length>=3)
 let f=q.pop(),g=q.pop(),z=q.pop()
 
 q.push(ap(g,z),z);v=f
 }
 ok(q.at(-1).p===1-u.p && q.at(-1).l.l===S && q.at(-1).l.r===S)
 }
 }
}

const probes=new Set(),ends=new Set()
for(let [idx,c] of calls.entries())for(let x of bits){
 const i=ctrl(idx,x),n=idx+1,q=n===50?atom(ap(F,S,F,F,O(ap(S,ap(S,S,S),S))).p) :atom(P[calls[n].p])
 const Q=atom(P[c.q]),h=c.h===A?get(A):atom(P[c.h]),line=I(Q,[S,save(q),T,S,ap(W,O(O(h)))])
 let y=Y(q,x),k=K(h,y),w=word(ap(line,t(x)),10)
 ok(line.p===P[c.p])
 if(table.rows[idx][5]){
 let v=table.rows[idx][5]===2?66:70
 let a=word(ap(get(c.q),k),v)
 let u=k;for(let j=0;j<(v===66?6:7);j++)u=ap(F,u)
 let b=ret(x,t(ret(y,t(u))))
 if(n===50)ends.add(a)
 probes.add(a);add(i,ctrl(n,b),w+a);continue
 }
 cmd(i,w,B,atom(k.p),'')
 for(let j of [0,3])for(let z of bits){
 let r=Rqs[j](z),a=ret(y,r),m=word(ap(k,r),j?13:11)
 let id=c.w[0]||A,b=c.h,steps=0
 while(b!==id){b=R[L[b]];steps++;ok(steps<=2)}
 cmd(node(j,k,z),m+word(ap(get(c.h),a),steps),A,atom(a.p),'')
 for(let v of bits){if(v.p===a.p)continue;
 let out=j?ctrl(0,v):ctrl(n,ret(x,t(v)))
 let u=word(ap(a,t(v)),j?16:9)+(j?'':word(ap(y,t(v)),13))
 add(node(0,a,v),out,u)
 }
 }
}
console.log('ends',...ends)

for(let x of bits){
 let b=t(x),a=I(get(A),[t(O(p))])
 add('init','initial'+node(0,ap(t(O(p)),b),ap(t(O(p)),b)),word(ap(S,a,atom(1),b),6))
 for(let z of bits){
 let h=ap(t(O(p)),t(x))
 add('initial'+node(0,h,z),ctrl(0,z),word(ap(h,t(z)),7))
 for(let j of [1,2])add(node(j,h,z),node(j,x,z),word(ap(h,Rqs[j](z)),10-j))
 }
}

ok([...E.values()].reduce((v,a)=>v+a.size,0)===616)
const short='1000011101',single='00011101111'
function check(m){
 const seen=new Set(['init:0']);let transfers=0
 for(let state of seen){
 let [v,k]=state.split(':')
 for(let [u,b] of E.get(v)?.values()||[]){
 let w=m.slice(0,+k)+b;ok(!w.includes(m))
 while(!m.startsWith(w))w=w.slice(1)
 seen.add(u+':'+w.length);transfers++
 }
 }
 if(m===single)ok(seen.size===207&&transfers===1270)
 console.log(m,seen.size,transfers)
}
console.log('edges',[...E.values()].reduce((v,a)=>v+a.size,0))
check(short);check(single)
ok(ends.size===2)
for(let w of ends){let z=w+'00001110111111';ok(z.indexOf(single)===67);ok(z.indexOf(short)===(w.endsWith('1')?65:-1))}

// Independent product using a subset of prefix lengths.
let active=[[ "init",0 ]],done=new Set(["init:0"]),mask=[0,0]
for(let i=0;i<single.length;i++)mask[+single[i]]|=1<<i
for(const [v,x] of active)for(const [u,w] of E.get(v)?.values()||[]){
 let y=x
 for(const b of w){y=(2*y+1)&mask[+b];ok(!(y&1024))}
 const key=u+":"+y
 if(!done.has(key)){done.add(key);active.push([u,y])}
}
ok(active.length===207)
