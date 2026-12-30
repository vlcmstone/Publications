"use strict"
// node Seed.js "$R" 0 2000000 | ./replay
const B=require(process.argv[2]+'/Checks/Builder.js'),fs=require("fs")
const wl=fs.readFileSync(process.argv[2]+'/WolframLanguage/Fixed50.wl','utf8')
function get(n){return JSON.parse(wl.match(new RegExp("^"+n+"=(.*);$","m"))[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))}
const rows=get("rows"),{seed,L,R,metric}=B.constructors({order:rows.map(r=>r[0]),rows:rows.map(r=>r.slice(1))})
const w=process.argv[3]==="empty"?"":process.argv[3],limit=Number(process.argv[4])
if(!Number.isSafeInteger(limit)||limit<=0)throw Error("positive step limit required")
const t=JSON.parse(fs.readFileSync(__dirname+"/Small.json","utf8")).find(t=>t.w===w)
t.name="send"+w;t.forecast=limit
const ch=B.channel(B.program(t.mat),Array.from(t.z,Number)),x=seed(ch)
if(ch.join('')!==t.channel||metric(x).leaves!==t.leaves)throw Error('seed mismatch')
console.log(t.name,t.forecast,t.raw,x,L.length)
console.log(get('SmallTableS').flat(2).join(' '))
console.log(L.slice(2).map((l,i)=>l+' '+R[i+2]).join('\n'))
