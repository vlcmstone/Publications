"use strict"
// Run from the extracted verification root with node Extensions/Common/Join.js .
const fs=require("fs"),dir=process.argv[2]
const src=fs.readFileSync(dir+"/Checks/Decision.js","utf8")
const ref=JSON.parse(fs.readFileSync(dir+"/Extensions/Progressive/Writers.json","utf8")).report
Function("require","__dirname","ref","console",src.split("function word")[0]+ ';('+audit.toString()+')()')(n=>n==="./Builder.js"?require(require("path").resolve(dir,"Checks/Builder.js")):require(n),dir+"/Checks",ref,console)
function audit(){
 for(let i=2;i<L.length;i++)get(i)
 let total=0,runs=0
 for(let row of calls)for(let [alt,x0] of row.w.entries())for(let y of [0,1])for(let u of [0,1]){
 let a=ret(atom(y),rho(get(root),atom(u))),x=get(x0),q=[a],h=new Uint8Array(53738),n=0
 let rec=ref.find(r=>r[0]===row.tag&&r[1]===alt&&r[2]===a.p)
 for(;n<rec[3]+43;n++){
 if(n===rec[3])ok(x===a)
 while(x.l){q.push(x.r);x=x.l}
 ok(x===S&&q.length>=3)
 let f=q.pop(),g=q.pop(),z=q.pop()
 h[n%h.length]=1-z.p;q.push({l:g,r:z,p:g.p^z.p},z);x=f
 }
 let bit=d=>h[(n-1-d)%h.length],c=bit(0),suf=Array.from({length:17},(_,i)=>bit(16-i)).join("")
 ok(c===1-a.p&&suf===(c?"00011000110011001":"11100111001100110"))
 ok([1698,8013,49537,51395,53577,53737].every((d,i)=>bit(d)===rec[i+4]))
 let out=[1698,49537,51395].every(d=>bit(d)===c)?bit(53737)^c:null
 ok(out===(row.tag===33?0:row.tag===63?1:null))
 total+=n;runs++
 }
 ok(total===16623080&&runs===188)
 console.log(JSON.stringify({total,runs}))
}