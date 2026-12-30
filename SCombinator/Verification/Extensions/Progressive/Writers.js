"use strict"
const model=require("../../Checks/Builder.js")
const original=JSON.parse(require("fs").readFileSync(require("path").join(__dirname,"../../WolframLanguage/Fixed50.wl"),"utf8").match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const make=r=>model.constructors({order:r.map(x=>x[0]),rows:r.map(x=>x.slice(1))})
const ok=b=>{if(!b)throw Error("projection")}
function classify(bit=0){
 const {L,R,calls,metric,p}=make(original)
 ok(metric(p).leaves%2===0&&calls.length===50)
 const par=[0,1];for(let i=2;i<L.length;i++)par.push(par[L[i]]^par[R[i]])
 const data=[]
 for(let c of calls)for(let j=0;j<c.w.length;j++){
 let x=c.w[j],a={p:bit},q=[a],trace=[]
 const parity=t=>typeof t==="number"?par[t]:t.p
 while(x!==a){
 while(x!==a&&x!==1){if(typeof x==="number"){q.push(R[x]);x=L[x]}else{q.push(x.r);x=x.l}}
 if(x===a)break
 ok(q.length>=3)
 let f=q.pop(),g=q.pop(),z=q.pop()
 ok(z!==1)
 trace.push(1^parity(z))
 q.push({l:g,r:z,p:parity(g)^parity(z)},z);x=f
 }
 ok(q.at(-1).l===2&&parity(q.at(-1))===1-bit)
 data.push({tag:c.tag,j,odd:par[c.h],w:trace.reverse().join("")})
 }
 return data
}
module.exports=classify
function verify(){
 const count={},report=[]
 for(const bit of [0,1]){
 const data=classify(bit)
 ok(data.length===47)
 for(let {tag,j,odd,w} of data){
 const at=d=>+w[d-43]
 const [v,s,a,b,c,d]=[1698,8013,49537,51395,53577,53737].map(at)
 ok(w.length>=53695)
 let wanted=tag===33?0:tag===63?1:null
 let normalized= v===1-bit&&a===1-bit&&b===1-bit?d^1^bit:null
 ok(normalized===wanted)
 if(bit===odd){
 ok((!bit&&s*b*c?1-d:null)===wanted)
 ok((!bit&&a*b?1-d:null)===wanted)
 }
 const key=[bit,v,a,b].join("")
 ;(count[key]??=[]).push(tag+(j?"R":""))
 report.push([tag,j,bit,w.length,v,s,a,b,c,d])
 }
 }
 console.log(JSON.stringify({count,report}))
}
if(require.main===module)verify()
