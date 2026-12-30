"use strict"
// node Checks/Nonempty.js read0 | ./nonempty
const B=require('./Builder.js'),fs=require("fs")
const wl=fs.readFileSync(__dirname+'/../WolframLanguage/Fixed50.wl','utf8')
function get(n){return JSON.parse(wl.match(new RegExp("^"+n+"=(.*);$","m"))[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))}
const rows=get("rows"),{seed,L,R,metric}=B.constructors({order:rows.map(r=>r[0]),rows:rows.map(r=>r.slice(1))})
const t=require('./Nonempty.json').find(t=>t.name===process.argv[2])
const ch=B.channel(B.program(t.mat),Array.from(t.z,Number)),x=seed(ch)
console.error(t.name,metric(x))
console.log(t.name,t.forecast,t.raw,x,L.length)
console.log(get('SmallTableS').flat(2).join(' '))
console.log(L.slice(2).map((l,i)=>l+' '+R[i+2]).join('\n'))
