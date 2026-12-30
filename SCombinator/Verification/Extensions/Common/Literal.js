"use strict"
// node Literal.js "$R" small:0 2000000
// Bounded literal head steps. Keep the ENTIRE argument stack.
const fs=require("fs"),dir=process.argv[2],name=process.argv[3],limit=Number(process.argv[4])
const model=require(dir+"/Checks/Builder.js")
let file=name.startsWith("small:")?"Small":"Trace"
let log=JSON.parse(fs.readFileSync(__dirname+"/"+file+".json","utf8"))
let row=log.find(r=>file==="Small"?r.w===name.slice(6):r.name===name)
let ch=Array.from(row.ch||row.channel,Number)
const wl=fs.readFileSync(dir+"/WolframLanguage/Fixed50.wl","utf8")
const rows=JSON.parse(wl.match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const {seed,L,R,metric}=model.constructors({order:rows.map(r=>r[0]),rows:rows.map(r=>r.slice(1))})
const ok=x=>{if(!x)throw Error("literal")}
let x=seed(ch),N=L.length
ok(metric(x).leaves===row.leaves&&Number.isSafeInteger(limit)&&limit>0)
const cap=5200000,A=new Uint32Array(cap),B=new Uint32Array(cap),refs=new Uint32Array(cap),P=new Uint8Array(cap)
A.set(L);B.set(R);P[1]=1;for(let i=2;i<N;i++)P[i]=P[A[i]]^P[B[i]]
let count=N,free=0,q=[],ring=new Uint8Array(65536),reg=0,steps=0,events=[],alarms=[],flat=[],hash=0
while(steps<limit){
 while(x!==1){
 let l=A[x],r=B[x];ok(l&&r)
 if(x>=N&&!--refs[x]){A[x]=free;free=x}
 else {if(l>=N)refs[l]++;if(r>=N)refs[r]++}
 q.push(r);x=l
 }
 ok(q.length>=3)
 let f=q.pop(),g=q.pop(),z=q.pop()
 if(!free&&count>=cap)break
 let k=free||count++;if(free)free=A[k]
 A[k]=g;B[k]=z;refs[k]=1;if(z>=N)refs[z]++
 P[k]=P[g]^P[z];x=f;q.push(k,z)
 let b=1-P[z];ring[steps&65535]=b
 reg=((reg<<1)|b)&131071;hash=(Math.imul(hash,16777619)^b)>>>0
 if(z===1)flat.push(steps)
 steps++
 if(steps>=11&&(reg&2047)===239)alarms.push(steps)
 if(steps>=53738&&(reg===118374||reg===12697)){
 let get=d=>ring[(steps-1-d)&65535]
 if(get(1698)===b&&get(49537)===b&&get(51395)===b)events.push([steps,get(53737)^b])
 }
}
if(file==="Trace")ok(JSON.stringify(row.local.filter(t=>t[0]<=steps))===JSON.stringify(events))
console.log(JSON.stringify({name,limit,steps,count,events,alarms,flat,hash}))