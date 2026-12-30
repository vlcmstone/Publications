"use strict"
// node Probe.js "$R"
const fs=require("fs"),dir=process.argv[2],wl=fs.readFileSync(dir+"/WolframLanguage/Fixed50.wl","utf8")
const parse=s=>JSON.parse(s.replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const original=parse(wl.match(/^rows=(.*);$/m)[1]), small=parse(wl.match(/^SmallTableS=(\{[^;]+\});/m)[1])
const ok=b=>{if(!b)throw Error('check')}
function variant(){
 let rows=JSON.parse(JSON.stringify(original)),by=t=>rows.find(r=>r[0]===t)
 by(30)[3][0][0]='gate';by(31)[3][0]=['end',Array(5).fill(null)]
 function r(t,from,test,to,b,note=2){return [t,from,4,[[to,[b,null,null,null,-1]]],test,note,0]}
 return [...rows.slice(0,rows.indexOf(by(53))),r(53,'gate',1,'plain',0),r(54,'gate',0,'say',1),r(55,'say',0,'digit',0),r(58,'plain',0,'write',0),by(56),r(57,'digit',1,'plain',0,0),by(59),r(60,'digit',0,'plain',1,1),by(61)]
}
function make(rows){
 let module={exports:{}}
 eval(fs.readFileSync(dir+"/Checks/Builder.js","utf8"))
 return {...module.exports,...module.exports.constructors({order:rows.map(r=>r[0]),rows:rows.map(r=>r.slice(1))})}
}
const patterns=["1110011100110011","0001100011001100"]
function detector(){
 let p="",first=true,ns=0,wait=0,state=1,gap=2,count=0,done=false
 let res={raw:"",bits:"",events:[],pulse:"",commit:0}
 function clock(h,i){
 if(h){count=gap===1?count+1:1;gap=0;ok(count<=3)}
 else if(gap<2&&++gap===2){if(count>=2){res.bits+=count-2;res.events.push(i)}count=0}
 }
 function step(b,i){
 if(done)return
 let [e,y]=small[state-1][+b];state=y
 if(wait){if(--wait===0){ok(e===3);res.commit=i;done=true}else ok(e===0);return}
 let expected=0
 if(p.length===16){
 if(p.at(-1)===b){if(++ns===3)wait=49}
 else{
 if(!first){let h=ns?0:+p[0];res.pulse+=h;clock(h,i)}
 first=false;expected=ns
 if(ns)res.raw+=ns-1
 ns=0
 }}
 ok(expected===e);p+=b;while(!patterns.some(a=>a.startsWith(p)))p=p.slice(1)
 }
 return {step,res}
}
function verify(rows){
 const {L,R,ap,metric,calls,p,constants,commands,A,B}=make(rows)
 const T=ap(1,1),P=()=>{let a=[0,1];for(let i=2;i<L.length;i++)a.push(a[L[i]]^a[R[i]]);return a}
 const parity=P();let odd=[],writers=0
 for(let c of calls){
 if(parity[c.h])odd.push(c.tag)
 if(c.w.length)ok(commands.get(c.q)[1].at(-1)===B)
 for(let id of c.w){
 writers++
 for(let bit of [0,1]){
 const atom={p:bit};let q=[atom],x=id
 const par=u=>typeof u==="number"?parity[u]:u.p
 while(x!==atom){
 while(x!==1&&x!==atom){if(typeof x==='number'){q.push(R[x]);x=L[x]}else{q.push(x.r);x=x.l}}
 if(x===atom)break
 ok(q.length>=3);let f=q.pop(),g=q.pop(),z=q.pop()
 if(q.length>100)q=q.slice(-20)
 q.push({l:g,r:z,p:par(g)^par(z)},z);x=f
 }
 ok(q.at(-1).l===T&&par(q.at(-1))===1-bit)
 }}
 }
 let long=[]
 for(let bit of [0,1]){
 let q=[ap(T,bit?1:T)],x=p,w=""
 for(let i=0;i<80;i++){
 while(x!==1){q.push(R[x]);x=L[x]}
 ok(q.length>=3);let f=q.pop(),g=q.pop(),z=q.pop();w+=1-parity[z]
 let k=ap(g,z);while(parity.length<L.length)parity.push(parity[L[parity.length]]^parity[R[parity.length]])
 q.push(k,z);x=f
 }
 long.push(w.slice(10,27))
 }
 return {writers,odd,long,root:metric(p).leaves%2,empty:constants.empty.leaves,extra:constants.blocks.map(b=>b.added/2)}
}
if(require.main===module)console.log(JSON.stringify([verify(original),verify(variant())]))
module.exports={original,variant,make,detector,ok,small,patterns}
