"use strict"
const {universal,encode,lit,pairs}=require("./U.js"),{program}=require(process.argv[2]+"/Checks/Builder.js")
function ok(a){if(!a)throw Error("test")}
let U=universal(),file=program(U.map(r=>r.map(e=>{let t=e?e.slice(0,3):null;return [t,t]})))
const saved=require("fs").readFileSync(__dirname+"/Universal.hex","utf8").replace(/\s/g,"").replace(/./g,c=>parseInt(c,16).toString(2).padStart(4,"0"))
ok(saved===file.join(""))
file=Array.from(saved,Number)
let i0=0
function entry(){
 if(file[i0++])return null
 let w=file[i0++];ok(!file[i0++]);let d=file[i0++],q=0
 while(!file[i0++])q=2*q+file[i0++]
 return [q,w,d]
}
let rows=U.map(r=>r.map(e=>{let a=entry(),b=entry();ok(JSON.stringify(a)===JSON.stringify(b)&&JSON.stringify(a)===JSON.stringify(e&&e.slice(0,3)));return a}))
ok(i0===file.length)
function run(M,x,max=5000000,count=20){
 let z=encode(M,x),t=[...z].map(Number),h=0,q=0,w="",events=[],moves=0,base=t.length-2
 let a=Array.from(pairs(x)+"0",Number),j=0,p=0,out="",n=0
 while(n<count&&M[p][a[j]||0]){
 let [u,b,d,e]=M[p][a[j]||0];if(e!=null)out+=e
 a[j]=b;j=Math.max(0,j+2*d-1);p=u;n++
 }
 let halt=!M[p][a[j]||0]
 for(;moves<max;moves++){
 let e=rows[q][t[h]||0];if(!e)break
 let [u,b,d]=e
 if(h===t.length){
 let log="";for(let k=base-2;t[k]===1;k-=26)log=t[k-1]+log
 ok(log===w+b&&h===base+2+w.length);w+=b;events.push(moves+1)
 }
 t[h]=b;h+=d?1:-1;q=u
 if(h<0){t.unshift(0);h=0;base++}
 }
 let raw=null
 if(moves<max){
 raw="";let k=h
 while(t[k]){raw+=t[k+1]||0;k+=2}
 ok(halt&&raw===lit(out)&&w===out&&k===base-1&&t[k]===0)
 }else ok(!halt&&w.startsWith(out))
 return {M,x,z:z.length,nodes:1315029+648*(file.length*2+1+z.length),moves,w,raw,events}
}
const seq=w=>[...w].map((b,i)=>[0,1].map(a=>[i+1,a,1,+b])).concat([[null,null]])
let cases=["","0","1","00","01","10","11","00100"].map(w=>run(seq(w),""))
for(let x of ["","0","1","00100","1100","11111111"]){
 // Copy paired input until its zero control bit.
 let M=[[null,[1,1,1,null]],[[0,0,1,0],[0,1,1,1]]]
 let r=run(M,x,8000000,40);ok(r.w===x);cases.push(r)
}
let repeat=e=>[0,1].map(a=>[0,a,1,e])
for(let M of [[repeat(1)],[[[1,0,0,0],[1,1,0,0]],[ [0,0,1,1],[0,1,1,1] ]],[[[1,1,0,1],[1,1,0,1]],[[1,0,0,null],[1,1,0,null]]],[repeat(null)]])cases.push(run(M,"",500000,6))
for(let x of ["000","100","101","110","111","0000","1000","0".repeat(12),"1".repeat(12),"01".repeat(6),"1"+"0".repeat(11)]){
 let M=[[null,[1,1,1,null]],[[0,0,1,0],[0,1,1,1]]]
 let r=run(M,x,8000000,40);ok(r.w===x);cases.push(r)
}
let checks=0,total=0
for(let x of ["","0","1","00","10","01","11"])for(let b of [0,1])for(let d of [0,1])for(let e of [null,0,1])for(let q of [1,2])for(let r of [0,1]){
 let a=[q,b,d,e],M=[[a,a],[[2,1,1,0],[2,0,0,1]],[null,null]]
 if(!r)M[0][1]=null
 let result=run(M,x);total+=result.moves;checks++
}
console.log(JSON.stringify({states:U.length,bits:file.length,checks,total,cases}))
