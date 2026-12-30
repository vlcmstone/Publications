"use strict"
const fs=require("fs"),get=p=>fs.readFileSync(p,"utf8"),model=require("./Builder.js")
const rows=JSON.parse(get("WolframLanguage/Fixed50.wl").match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const {L,R,calls,program,channel}=model.constructors({order:rows.map(r=>r[0]),rows:rows.map(r=>r.slice(1))})
const check=b=>{if(!b)throw Error('mismatch')}
let hs=[];const base=L.length, P=[0,1],records=[],suffixes=["11100111001100110","00011000110011001"]
for(let i=2;i<base;i++)P.push(P[L[i]]^P[R[i]])
const ref=JSON.parse(get("Extensions/Progressive/Writers.json")).report
for(let e of [0,1])for(let row of calls)for(let [alt,x0] of row.w.entries()){
 let x=x0,stack=[0],hist=new Uint8Array(56534),n=0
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
 records.push(rec);hs.push(Uint8Array.from({length:56534},(_,i)=>hist[(n-1-i)%hist.length]^c))
 let bit=v[0]===c&&v[2]===c&&v[3]===c?c^v[5]:null
 check(bit===(row.tag===33?0:row.tag===63?1:null))
}
check(records.length===94)
for(let e of [0,1])console.log(e,records.filter(x=>x[2]===e&&x[6]!==e&&x[7]!==e).map(x=>[x[0],x[1]]))

const t=records.flatMap(([n],i)=>n===33||n===63?[i]:[]);
const blocker=records.findIndex(x=>x[0]===20)
for(let width of [53695,56534]){
 let mask=[]
 for(let j=0;j<width;j++){
 let v=hs[t[0]][j]
 if(!t.every(i=>hs[i][j]===v))continue
 let a=[0,0,0]
 for(let i=0;i<94;i++)if(hs[i][j]===v&&!t.includes(i))a[i>>5]|=1<<(i%32)
 mask.push(a)
 }
 let n=0
 for(let a of mask)if(!(a[blocker>>5]&(1<<(blocker%32)))){
 n++;for(let b of mask)check((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2]))
 }
 console.log({width,admissible:mask.length,blockerMasks:n})
}
for(let [n,i] of [['zero',156054953],['repeat',167101666],['left',149079906]]){
 const z=get('Evidence/Windows/window-'+n+'-'+i+'.txt').trim()
 check(z.length===53738&&get('Evidence/Stream-'+n+'.txt').includes('emit '+i+' '+Number(n==='repeat')))
 if(n==='zero')globalThis.firstWindow=z
 if(n==='repeat')check(z[0]!==globalThis.firstWindow[0]&&z.slice(1)===globalThis.firstWindow.slice(1))
 let c=+z.at(-1),row=n==='repeat'?63:33
 let idx=records.findIndex(x=>x[0]===row&&x[2]===1-c)
 for(let j=0;j<53695;j++)check(hs[idx][j]===(c^Number(z.at(-44-j))))
 console.log(n,i,z.slice(-43))
}
delete globalThis.firstWindow

