"use strict"
// Controlled negative tests. Work on in-memory copies only.
const fs=require("fs"),src=fs.readFileSync(__dirname+"/U.js","utf8")
const faults=[
 ["lost zero",'go(1,k+b,1)','go(1,k+b,c)'],
 ["landing","walk(\"land\",-1,\"end\")","walk(\"land\",1,\"end\")"],
 ["split","+\"011\"","+ \"111\""],
 ["guard","b?4:1","b?3:1"],
 ["overwrite","go(R-1,\"carry\"+e+b,c)","go(R-1,\"carry\"+e+c,c)"],
 ["polarity","B(b),\"present\"","B(1-b),\"present\""]]
function observe(code){
 let m={};Function("module",code)(m)
 const {universal,encode,pairs,lit}=m.exports
 const M=[[null,[1,1,1,null]],[[0,0,1,0],[0,1,1,1]]],U=universal()
 for(let x of ["0","01","10","00100"]){
 let a=Array.from(encode(M,x),Number),h=0,q=0,w="",i=0
 while(i<400000&&U[q][a[h]||0]){
 let [u,b,d]=U[q][a[h]||0];if(h===a.length)w+=b
 a[h]=b;h+=d?1:-1;if(h<0){a.unshift(0);h=0}q=u;i++
 }
 if(i===400000||w!==x||!a.slice(h).join("").startsWith(pairs(lit(x))+"0"))return [x,w.slice(0,12),i,i===400000?"cutoff":"mismatch"]
 }
 return null
}
if(observe(src))throw Error("baseline")
for(let [n,a,b] of faults){
 if(!src.includes(a))throw Error(n)
 let r=observe(src.replace(a,b))
 if(!r)throw Error("undetected "+n)
 console.log(JSON.stringify([n,...r]))
}