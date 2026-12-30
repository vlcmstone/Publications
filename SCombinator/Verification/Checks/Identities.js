// Adapted from the project's Finite.js. Added ancestry and corrected envelope.
"use strict"
// Standalone finite audit. Inputs are eight independent holes. No import,
// machine table, assumed traces or predicates from the implementation.
function equations(){
const app=(f,...l)=>l.reduce((u,v)=>[u,v],f)
const S=null,U=x=>[S,x],D=x=>U(U(x)),T=U(S),F=[T,S],W=D(T),A=app(S,F,T)
const I=(k,...v)=>v.reduceRight((l,x)=>[D(l),x],k)
const body=app(S,app(S,T,S),S),B=I(body,W),C=I(body,U(F)), t=a=>[T,a],s=a=>U(t(a)), d=x=>U([W,x]),e=x=>U(app(S,F,x))
const rho=(p,z)=>app(S,[s(p),d(S)],d(z)),cell=(h,x)=>[U(D(h)),t(U(x))],view=(x,y)=>[y,[t(U(x)),y]],plain=(x,y)=>[t(U(x)),t(y)]
const cap=p=>[d(S),U([s(p),d(S)])],save=q=>app(S,U(T),D(I(q,T))),Y=(q,x)=>[save(q),s(x)],K=(h,y)=>app(W,D(h),s(y)),line=(Q,h,q)=>I(Q,S,save(q),T,S,[W,D(h)]),ret=(y,z)=>[s(y),z]
const label=b=>U(app(S,app(S,b?U(T):S,S),S))
const [x,y,z,p,q,h,Q,k]='xyzpqhQk'
const tests=[]
const add=(n,u,r,src,watch="call")=>{
 const srcs=src.split(' = ')
 let f=u,l=[],dups=[],lineage=[0],carry=[]
 for(let i=0;i<n;i++){
   while(Array.isArray(f)){l.push(f[1]);carry.push(lineage);f=f[0];lineage=f?.history||[]}
   if(f!==null||l.length<3)throw Error(src)
   let a=l.pop(),b=l.pop(),c=l.pop()
   if(!Array.isArray(c)&&c!==x&&c!==y)throw Error('dup '+src+' '+i)
   dups.push(c)
   carry.pop();carry.pop();lineage=carry.pop(); if(lineage.length)lineage=lineage.concat(i+1)
   f=app(a,c,[b,c]); f.history=f[0].history=f[1].history=lineage
 }
 while(l.length){f=[f,l.pop()];f.history=carry.pop()}
 let g=f
 let i=0
 while(JSON.stringify(r)!==JSON.stringify(g)){if(!Array.isArray(g)) throw Error('mismatch '+src);g=g[0];i++}
 if(!g.history?.length||(watch!=="call"&&!g[0].history?.length)||(watch==="split"&&!g[1].history?.length))throw Error("root "+src)
 tests.push({lineage:g.history,n,u,r,srcs,watch,extra:i,dups})
}
add(2,[I(A,t(U(p))),t(x)],[A,plain(p,x)],'ins A [t (U p)] ⬝ t x = A ⬝ plain p x')
add(6,[I(k,S,T,U(D(h))),x],[k,cell(h,x)],'ins k [a,T,delta h] ⬝ x = k ⬝ cell h x')
add(3,[A,x],[x,t(x)],'A ⬝ x = x ⬝ t x')
add(25,[B,x],[x,d(x)],'Bop ⬝ x = x ⬝ d x')
add(22,[C,x],[x,e(x)],'C ⬝ x = x ⬝ e x')
add(3,[cell(h,x),y],[h,view(x,y)],'cell h x ⬝ y = h ⬝ view x y')
for(let [f,l,r,ns,u] of [
[plain(x,y),x,y,[7,0,9,8],'plain x y'],[view(x,t(y)),x,y,[9,11,11,10],'view x (t y)'],[view(x,d(y)),y,x,[7,9,18,17],'view x (d y)'],[view(x,e(y)),y,y,[6,8,15,13],'view x (e y)'],[Y(q,x),null,x,[0,0,12,11],'Y q x'],[K(h,y),null,y,[0,0,12,11],'K h y'],[ret(y,t(x)),y,y,[9,0,8,7],'ret y (t x)'],[ret(y,rho(p,x)),p,y,[16,0,8,7],'ret y (rho p x)']
])ns.forEach((n,j)=>{if(!n)return;let a=[t(z),rho(p,z),d(z),e(z)][j],b=['t z','rho p z','d z','e z'][j],o=j<2?l:r;add(n,[f,a],[o,a],u+' ⬝ '+b+' = '+o+' ⬝ '+b)})
add(10,[line(Q,h,q),t(x)],[Q,K(h,Y(q,x))],'line Q h q ⬝ t x = Q ⬝ K h (Y q x)')
add(14,[cap(p),d(x)],[x,rho(p,x)],'cap p ⬝ d x = x ⬝ rho p x')
add(11,[K(h,y),t(z)],[h,ret(y,t(z))],'K h y ⬝ t z = h ⬝ ret y (t z)')
add(13,[K(h,y),rho(p,z)],[h,ret(y,rho(p,z))],'K h y ⬝ rho p z = h ⬝ ret y (rho p z)')
add(13,[Y(q,x),t(z)],[q,t([s(x),t(z)])],'Y q x ⬝ t z = q ⬝ t (bridge x z)')
for(let b of [false,true])add(1,[app(S,h,label(b)),x],app(h,x,[label(b),x]),'a ⬝ h ⬝ label '+b+' ⬝ x = h ⬝ x ⬝ (label '+b+' ⬝ x)','note')
add(8,[[s(x),t(z)],d(y)],[x,d(y)],'bridge x z ⬝ d y = x ⬝ d y')
add(7,[[s(x),t(z)],e(y)],[x,e(y)],'bridge x z ⬝ e y = x ⬝ e y')
add(1,[app(S,h,k),x],[[h,x],[k,x]],'a ⬝ h ⬝ k ⬝ x = h ⬝ x ⬝ (k ⬝ x)','split')
add(1,[app(S,k,T),x],[k,x],'a ⬝ k ⬝ T ⬝ x = k ⬝ x')
add(2,[[D(k),F],x],[k,[F,x]],'twice k ⬝ F ⬝ x = k ⬝ (F ⬝ x)')
add(2,[[F,x],y],[x,y],'F ⬝ x ⬝ y = x ⬝ y')
for(const script of ["001101111","0011011111"]){
 let ask=A
 for(let b of [...script].reverse())ask=b==="0"?app(S,ask,T):[D(ask),F]
 let input=K(A,Y(q,x)); for(let b of script)if(b==="1")input=[F,input]
 add(script.length===9?66:70,[ask,K(A,Y(q,x))],[q,t([s(x),t([s(Y(q,x)),t(input)])])],"probe = end")
}
return tests
}
function check(x,text="invariant"){if(!x)throw Error(text)}
function masks(v,map){
 if(v===null)return 256
 if(typeof v==="string")return 1<<"xyzpqhQk".indexOf(v)
 if(!map.has(v))map.set(v,masks(v[0],map)^masks(v[1],map))
 return map.get(v)
}
function patterns(t){
 const m=new Map(),l=t.dups.map(x=>masks(x,m))
 // Generate the affine image by adjoining one column at a time.
 let words=new Set([l.map(n=>+(!!(n&256))).join("")])
 for(let i=1;i<256;i*=2){
    if(!l.some(n=>n&i)) continue
    for(let w of [...words])words.add(l.map((n,j)=>+w[j]^+(!!(n&i))).join(""))
 }
 return [...words].sort()
}
function samples(d,p){return [...d].map(b=>p=p^1^+b).join("")}
const ts=equations(), bank=ts.map(t=>patterns(t))
{
 let first=0
 for(const [end,steps,tails] of [[6,61,27],[21,158,77],[31,101,48],[36,61,26],[44,23,11],[46,136,62]]){
   const rows=ts.slice(first,end)
   if(rows.reduce((u,t)=>u+t.n,0)!==steps||rows.reduce((u,t)=>u+t.extra,0)!==tails)throw Error('identity census '+end)
   first=end
 }
 if(first!==ts.length)throw Error('unexpected identity')
}
check(ts.length===46 && bank[44].length===4 && bank[45].length===4)
check(ts[3].lineage.join()==="0,1,2,3,4,5,12" && ts[4].lineage.join()==="0,1,2,3,4,5,11")
function graph(){
 const edges={}
 function link(from,to,d,n=0){(edges[from]??=[]).push([to,d,n])}
 function add(from,to,ids){for(let i of ids)for(let w of bank[i])link(from,to,w)}
 for(let b of ["0","1"])link("start","boot",b)
 add("boot","intro",[0]); add("intro","a",[2])
 add("a","a",[6,9,13,17,25,28])
 add("a","writer",[33])
 add("a","line",[35,6,28])
 add("b","b",[7,11,15,19,21,23,26,29,38])
 add("b","rho",[32])
 add("c","c",[8,12,16,20,22,24,27,30,39])
 for(let q of "abc")add(q,"op",[5])
 add("rho","rho",[10,14,18])
 add("rho","writer",[34])
 add("writer","op",[36])
 for(let a of ["","00","11"])link("writer","op",a)
 add("line","ask",[31])

 for(let q of ["ask","op"]){
   add(q,"op",[1])
   for(let i=0;i<3;i++)add(q,"abc"[i],[i+2])
 }
 for(let j of [44,45])for(let w of bank[j])link("ask","line",w,j-42)
 return edges
}

const names='start boot a b c rho writer line ask op intro'.split(' ')
const E=Object.entries(graph()).flatMap(([s,es])=>es.map(([t,d,i])=>[names.indexOf(s),names.indexOf(t),i,[...d].map(b=>1-b).join('')]))
const cost=ts.slice(0,44).map((t,i)=>[i,t.n,t.extra,t.lineage.slice(1),t.n+1-t.lineage.length])
check(Math.max(...cost.map(t=>t[4]))===19)
const J=require('./Arcs.json').flatMap((a,s)=>a.map(([t,h,w])=>[s,t,h,w]))
const keys=a=>new Set(a.map(x=>JSON.stringify(x)))
const X=keys(E),Y=keys(J)
console.log(E.length,J.length,X.size,Y.size,[...X].filter(x=>!Y.has(x)).slice(0,4),[...Y].filter(x=>!X.has(x)).slice(0,4))

check(JSON.stringify(E.map(JSON.stringify).sort())===JSON.stringify(J.map(JSON.stringify).sort()))

// cat Open.js Lineage.js | node
// Replay from naked expressions. Binary addresses, no object history, no argument stack.
{
const tree=Array.isArray,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
const S=null,O=a=>[S,a],T=O(S),F=[T,S],J=[[[F,S],F],F]
const tower=n=>n?O(tower(n-1)):S
const key=u=>[O([O(u),S]),S],tag=u=>O(key(u))
const tags=[0,8,37,38,39,40,47,48,50].map(i=>tag(tower(25+i)))
const forbidden=new Set([S,...[0,2,...Array.from({length:74},(_,i)=>i+3)].flatMap(i=>[key(tower(i)),tag(tower(i))])].map(a=>JSON.stringify(a)))
// Match a concrete tag against an open pattern, including holes inside a partial key.
function fits(a,b,env={}){
 if(typeof a==='string'){
   if(forbidden.has(JSON.stringify(b)))return false
   if(a in env)return eq(env[a],b)
   env[a]=b;return true
 }
 if(a===S||b===S)return a===b
 return fits(a[0],b[0],env)&&fits(a[1],b[1],env)
}
const erase=a=>tree(a)?[erase(a[0]),erase(a[1])]:a
function fire(t,line,stats){
 let p=t,d=0
 while(tree(p)){d++;p=p[0]}
 check(d>=3&&p===null,'open head')
 let v=t
 const ctx=[]
 for(let i=3;i<d;i++){ctx.push(v);v=v[0]}
 const [[[_,f],g],x]=v
 if(tags.some(m=>fits(g,m)))stats.push([line,JSON.stringify(g)])
 const born=(l,r)=>{const a=[l,r];if(v.mark)a.mark=v.mark.concat(line);return a}
 let y=born(born(f,x),born(g,x))
 for(const c of ctx.reverse()){
   const a=[y,c[1]];if(c.mark)a.mark=c.mark;y=a
 }
 return y
}
let conflicts=[],count=0,positions=0
for(const [i,t] of ts.entries()){
 let z=erase(t.u);z.mark=[0]
 for(let j=1;j<=t.n;j++){z=fire(z,j,conflicts);positions++}
 for(let j=0;j<t.extra;j++){check(z.mark,'suffix');z=z[0]}
 check(eq(z,t.r)&&eq(z.mark,t.lineage),'lineage '+i)
 if(t.watch!=='call')check(z[0].mark)
 if(t.watch==='split')check(z[1].mark)
 count++
}
console.log({count,positions,conflicts})
check(!conflicts.length)

check(fits(O([O('x'),S]),tags[1])&&fits(O(['x',S]),tags[1]))
check(!fits('x',tags[1])&&!fits(O('x'),tags[1]))
// A proper application without inherited mark can disappear before any H in its context.
const V=[[[S,S],S],S]
const witness=[V,S]
const reduced=fire(witness,1,[])
check(!eq(witness,reduced)&&eq(reduced,[[[S,S],[S,S]],S]))
// Last negative return of the terminal scan, q=J flag. Test substitution before reduction.
const flag=tag(S),q=[J,flag],a=ts[35]
function sub(t){return tree(t)?[sub(t[0]),sub(t[1])]:t==='q'?q:t}
function on(t){
 const cols=[]
 while(tree(t)){cols.unshift(t[1]);t=t[0]}
 check(t===S)
 return cols.slice(2).some(x=>eq(x,flag))
}
let z=sub(a.u)
for(let i=0;i<a.n;i++){check(!on(z));z=fire(z,i+1,[])}
check(on(z)&&a.n===13)
console.log('terminal',a.n)
z=sub(ts[44].u)
for(let i=0;i<66;i++){check(!on(z));z=fire(z,i+1,conflicts)}
check(on(z)&&!conflicts.length)
console.log('full final probe',66)
}

const patt=['1110011100110011','0001100011001100']
function advance(c,w){
 let d=c.slice(),out=[]
 for(let b of w){
  out.push(Math.max(...patt.map((p,i)=>(d[i]>>16&1)?(b==p[15]?2:3):0)))
  d=patt.map((p,i)=>{let a=1;for(let j=0;j<16;j++)if(p[j]==b&&(d[i]>>j&1))a|=2<<j;return a})
 }
 return [d,out]
}
const caps=[1,6,100862,81654,144358,480,34798,2558,6240,3080190,126].map(n=>{
 let c=[1,1]
 for(let j=1;j<=32;j++)if((Math.floor(n/2**j)%2)){
 let [v]=advance([1,1],patt[(j-1)%2].slice(0,Math.ceil(j/2)))
 c=c.map((a,i)=>a|v[i])}
 return c})
for(let [s,t,h,w] of J){
 let [v,r]=advance(caps[s],w),[,a]=advance([1,1],w)
 check(v.every((x,i)=>!(x&~caps[t][i])))
 check(r.every((x,i)=>x==a[i]&&x==(i===16?h:0)))
}
const delta=(i,j)=>i==0?({0:1,2:3,4:5}[j]||6):i==8?8:i==1&&j==0?2:i==3&&j==0?4:j==5&&[2,4,7].includes(i)?8:7
let R=new Set([0]);for(let i of R)for(let j of R){R.add(delta(i,j));R.add(delta(j,i))}
check(R.size===9)
let c=Array.from({length:9},(_,i)=>+(i==8))
for(let l=0;l<9;l++){let v=c.map((b,i)=>JSON.stringify([b,...[...R].map(j=>[c[delta(i,j)],c[delta(j,i)]])]))
 c=v.map(a=>v.indexOf(a))}
check(new Set(c).size==9)
console.log("masks, 9 classes OK")

{
const pair=Array.isArray, unary=t=>pair(t)&&t[0]===null, eq=(a,b)=>JSON.stringify(a)==JSON.stringify(b)
const last=t=>t===null||unary(t)||eq(t,[[null,[null,null]],null])
const nice=t=>!pair(t)||nice(t[0])&&nice(t[1])&&(t[1]!==null||t[0]===null||unary(t[0])&&last(t[0][1]))
const cargo=t=>['x','y','z'].includes(t)
const noKey=t=>!pair(t)?t===null||cargo(t):t[1]!==null||t[0]===null||unary(t[0])&&unary(t[0][1])
const noMark=t=>!pair(t)?t===null||cargo(t):!unary(t)||noKey(t[1])
let count=0
for(let [i,t] of ts.entries()){
 let z=t.u
 for(let j=0;j<t.n;j++){
  const r=[]
  while(pair(z)){r.unshift(z[1]);z=z[0]}
  const [f,g,x,...tail]=r
  check(z===null&&x!==undefined)
  z=tail.reduce((l,b)=>[l,b],[[f,x],[g,x]])
 }
 for(let k=0;k<t.extra;k++){
  let b=z[1];z=z[0];count++
  if(!(nice(b)&&(b===null||pair(b)&&noMark(b[0])))) throw Error("suffix "+i+" "+k)
 }
}
console.log("tails",count)
}