"use strict"
const fs=require("node:fs"),path=require("node:path")
const blind=JSON.parse(fs.readFileSync(path.join(__dirname,"..","Evidence/Blind.json"),"utf8")).increments
function check(b,...where){if(!b)throw Error(JSON.stringify(where))}
const S={n:1},ap=(l,r)=>({l,r,n:l.n+r.n}),app=(...xs)=>xs.reduce(ap)
const T=ap(S,S),F=ap(T,S),J=app(F,S,F,F)
// Only active spine and argument references needed. No old suffix is read.
function run(term,N,emit){
 let stk=[]
 function expose(u){while(u!==S){stk.push(u.r);u=u.l}}
 expose(term)
 for(let i=0;i<N;i++){
  check(stk.length>=3,i)
  let f=stk.pop(),g=stk.pop(),x=stk.pop()
  emit(i,x.n-1)
  stk.push(ap(g,x),x);expose(f)
 }
}
const h=n=>3*n*n+14*n+8
let n=0,sum=0,zeros=0,end=0,total=0,part=0
run(J,h(1000),(i,d)=>{
 if(i<blind.length)check(d===blind[i],"blind",i)
 if(!d){check(i===0);zeros++}
 if(i===end){n++;end=h(n-1);sum=0}
 const bit=n===1?+"00001110"[i]:+(i!==h(n-2)+6&&i!==end-1)
 check(d%2===bit,"trace",i)
 sum+=d;total+=d;part+=d
 if(n===1){check(d===[0,2,2,2,7,7,11,2][i]);part=0}
 else{
  const k=8+4*(n-1),p=i-h(n-2)+1
  if(p===3||p===6||p===7||p===10){
   check(part===({3:3*k+3,6:4*k+11,7:2,10:3*k+1})[p]);part=0
  }else if(p>10&&i===end-1){check(part===2);part=0}
  else if(p>10&&(p-10)%3===0){
   const t=(p-10)/3,u=8+4*(n-1-Math.ceil(t/2))
   check(part===(t%2?u+3*k+9:3*u+4*k+9));part=0
  }
 }
 if(i===end-1){let r=n-1;check(total===33+12*r**3+87*r**2+174*r)}
 if(i===end-1)check(sum===(n===1?33:36*(n-1)**2+138*(n-1)+99),"sum",n,sum)
})
check(zeros===1&&blind.length===4096)
let count=0
for(let c=0;c<1024;c++){
 let v=c?[...c.toString(2)].reverse().join(""):""
 for(let u=1;u<512;u++){
  let x=u.toString(2).slice(1),y=x+v+"1"+"0".repeat(v.length)
  let k=y.lastIndexOf("1"),m=y.length-k-1
  check(y.slice(0,k-m)===x&&y.slice(k-m,k)===v)
  count++
 }
}
function forest(k){return k===0?[]:[forest((k-1)>>1),...(k%2?[]:[[]])]}
function credit(t){return t.reduce((s,x)=>s+1+2*credit(x),0)}
const demand=t=>t.reduce((s,x)=>s+1+credit(x),0)
for(let k=0;k<=512;k++){
 let l=forest(k),r=l
 while(r.length){let [v,...w]=r;l=v.concat(l);r=v.concat(w)}
 check(demand(l)===k)
 if(k===3)check(JSON.stringify(l)==="[[],[[]]]")
 for(let j=k;j;j--){
  let [v,...tail]=l;l=v.concat(tail);r=v
  while(r.length){let [z,...w]=r;l=z.concat(l);r=z.concat(w)}
  check(demand(l)===j-1)
 }
}
const cell=b=>"011"+b+"000000000"
const lit=x=>"1101000000000"+cell(1)+[...x].map(cell).join("")
const decode=w=>{let y="";for(let i=26;i+13<=w.length;i+=13)y+=w[i+3];return y}
for(let i=1;i<512;i++){let x=i.toString(2).slice(1);check(decode(lit(x))===x)}
check(lit("0").length===39&&decode("0")===""&&decode("1")===""&&decode(lit("0").slice(0,38))==="")
console.log(JSON.stringify({steps:h(1000),blind:blind.length,flat:zeros,recodings:count,forests:513,literals:511}))

