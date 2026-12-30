"use strict"
// Check recorded evidence, without advancing an S computation.
const fs=require("node:fs"),path=require("node:path")
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,"..","Evidence/"+n+".json"),"utf8"))
function check(b,...where){if(!b)throw Error(JSON.stringify(where))}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
const common=["empty","id","right","110","111"],status=read("Status")
check(eq(status.complete,common),"scope")
const native=read("PortableNative"),node=read("PortableNode").jobs
let results=[]
for(let [i,name] of common.entries()){
 const job=["Empty","Id","Right","Bits110","Bits111"][i]
 const records=node.filter(x=>x.job===job)
 check(records.length===1,job)
 const r=records[0],j=r.first
 const a=i===0?native.empty:i<3?native.intervals.find(x=>x.job==="Thin"+job):read("Native"+name).jobs[0]
 check(a.word===r.word&&a.first===j&&(a.end??a.through)===r.through&&r.through===j+128,job)
 let result={name,word:a.word,first:j,through:r.through}
 if(i>=3){
  let t=0,h=null,k=0
  for(const seg of a.segments){
   const v=seg.state
   check(seg.offset===t&&seg.end>t&&seg.prior===h&&v.length===19&&v[0]===0&&v[1]===seg.end,name,t)
   t=seg.end;h=seg.sha256
   if(t<j)check(/^[0-9a-f]{64}$/.test(h)&&eq(v.slice(2,5),[-1,-1,-1]),name,t)
   else check(t===j+128&&h==null&&eq(v.slice(2,5),[j,j,j])&&v[7]===a.emitted,name,t)
   if(t===a.matched[k]){
    check(eq([v[8],v[9],v[11]],a.node[k]),name,t,"Node")
    k++
   }
  }
  check(t===a.through&&k===a.matched.length&&k===a.node.length&&k===(i===3?90:105)&&a.segments.length===(i===3?547:582),name)
  Object.assign(result,{emitted:a.emitted,segments:a.segments.length,matched:k})
  if(i===4)check(a.word==="1"&&a.emitted===8215916325&&j===8255904263&&status.provisional111===a.emitted&&status.first111===j&&status.through111===t,name)
 }
 results.push(result)
}
console.log(JSON.stringify(results))
