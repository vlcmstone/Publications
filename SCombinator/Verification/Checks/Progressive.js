"use strict"
const fs=require("fs"),get=p=>fs.readFileSync(p,"utf8"),model=require("./Builder.js")
const rows=JSON.parse(get("WolframLanguage/Fixed50.wl").match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const {L,R,calls,program,channel}=model.constructors({order:rows.map(r=>r[0]),rows:rows.map(r=>r.slice(1))})
const check=b=>{if(!b)throw Error('mismatch')}
const base=L.length, P=[0,1],records=[],suffixes=["11100111001100110","00011000110011001"]
for(let i=2;i<base;i++)P.push(P[L[i]]^P[R[i]])
const ref=JSON.parse(get("Extensions/Progressive/Writers.json")).report
for(let e of [0,1])for(let row of calls)for(let [alt,x0] of row.w.entries()){
 let x=x0,stack=[0],hist=new Uint8Array(53695),n=0
 L.length=R.length=P.length=base;P[0]=e
 while(x!==0){
  if(x!==1){stack.push(R[x]);x=L[x];continue}
  check(stack.length>=3&&n<5000000)
  x=stack.pop();let g=stack.pop(),z=stack.pop()
  hist[n++%hist.length]=1-P[z]
  let a=P.length;P.push(P[g]^P[z]);L.push(g);R.push(z);stack.push(a,z)
 }
 let h=stack.at(-1),c=1-e
 check(L[L[h]]===1&&R[L[h]]===1&&P[h]===c&&n>=hist.length)
 let v=[1698,8013,49537,51395,53577,53737].map(d=>hist[(n+42-d)%hist.length])
 let rec=[row.tag,alt,e,n,...v];check(JSON.stringify(rec)===JSON.stringify(ref[records.length]))
 records.push(rec)
 let bit=v[0]===c&&v[2]===c&&v[3]===c?c^v[5]:null
 check(bit===(row.tag===33?0:row.tag===63?1:null))
}
check(records.length===94)
for(let e of [0,1])console.log(e,records.filter(x=>x[2]===e&&x[6]!==e&&x[7]!==e).map(x=>[x[0],x[1]]))
const ends=JSON.parse(get("Checks/Arcs.json")).flat().filter(a=>a[1]===2).map(a=>a[2])
check(ends.length===4&&new Set(ends).size===4&&ends.every(w=>w.length===66))
for(let w of ends){
 let z=w.slice(-16)+"00001110"+"1111110"+"1111111110"
 check(!suffixes.some(s=>z.includes(s))&&z.indexOf("00011101111")===17&&z.lastIndexOf("00011101111")===17)
}
let sum=0
for(let {name,z,mat,raw,forecast:j} of JSON.parse(get("Checks/Nonempty.json"))){
 let i=0,q=0,w="",a=[...z].map(Number)
 for(;;){let [u,v]=mat[q][a[i]||0];check(JSON.stringify(u)===JSON.stringify(v));if(!u)break;check(u[2]===1&&i<4);q=u[0];a[i++]=u[1]}
 while(a[i]){w+=a[i+1]||0;i+=2}
 check(raw===w&&w[29]===name.at(-1)&&[39,40].includes(w.length))
 check(get("Evidence/Nonempty.txt").includes(name+" raw "+raw+" output "+w[29]+" commit "+j+" flat_from "+j+" alarm "+(j+12)+" through "+(j+128)))
 sum+=j+128
}
check(sum===13121650063)
let mat=[[1,0,1],[2,1,1],null].map(a=>[[a,a],[null,null]])
console.log("minimum",Math.min(...records.map(x=>x[3])),"steps",sum,"channel",model.channel(model.program(mat),[]).join(""))
