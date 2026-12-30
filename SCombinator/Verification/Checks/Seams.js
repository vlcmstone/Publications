"use strict"
// Load the open template definitions without running their other tests.
const src=require('node:fs').readFileSync(require('node:path').join(__dirname,'Identities.js'),'utf8')
const templates=Function(src.slice(0,src.indexOf('function check('))+';return equations()')()
const pair=Array.isArray
let steps=0,detached=0
for(const {n,u,r,watch,extra} of templates){
 let marks=new WeakSet([u]), z=u
 function link(a,b,flag){const v=[a,b];if(flag)marks.add(v);return v}
 for(let i=0;i<n;i++){
   let l=[]
   while(pair(z)){l.push(z);z=z[0]}
   if(z!==null||l.length<3)throw Error('opaque step')
   let f=l.pop()[1],g=l.pop()[1],cut=l.pop(),x=cut[1],b=marks.has(cut)
   z=link(link(f,x,b),link(g,x,b),b)
   while(l.length){let t=l.pop();z=link(z,t[1],marks.has(t))}
   steps++
 }
 for(let i=0;i<extra;i++){detached++;z=z[0]}
 if(!marks.has(z)||JSON.stringify(z)!==JSON.stringify(r))throw Error('lost active application')
 if(watch!=='call'&&!marks.has(z[0])||watch==='split'&&!marks.has(z[1]))throw Error('lost arm')
}
console.log('Retained applications',templates.length,steps,detached)
// Interpret the phase equations in the free algebra of expressions. The
// letter S is 0. No promise about a compiler or about validation is used.
function join(i,L,R){
 if(i===0)return [L,R]
 const [a,[mode,...xy]]=L,b=R[0],j=(x,y)=>join(i-1,x,y)
 const phase=mode<2?[mode+1,...xy,b]:mode===2?[3,j(j(xy[0],b),j(xy[1],b))]:[3,j(xy[0],b)]
 return [j(a,b),phase]
}
function leaf(i){return i?[leaf(i-1),[0]]:0}
function profile(i,t){return t===0?leaf(i):join(i,profile(i,t[0]),profile(i,t[1]))}
function step(t){let l=[];while(t!==0){l.push(t[1]);t=t[0]}
 if(l.length<3)return null
 let a=l.pop(),b=l.pop(),x=l.pop();t=[[a,x],[b,x]]
 while(l.length)t=[t,l.pop()]
 return t
}
let bank=[[],[0]],total=0
for(let n=1;n<=9;n++){
 if(n>1){bank[n]=[];for(let i=1;i<n;i++)for(let x of bank[i])for(let y of bank[n-i])bank[n].push([x,y])}
 for(let t of bank[n]){
  total++
  for(let i=1;i<=3;i++){
   const p=profile(i,t)[1],u=step(t)
   if(u===null?p[0]===3:p[0]!==3||JSON.stringify(p[1])!==JSON.stringify(profile(i-1,u)))throw Error('phase')
  }
 }
}
console.log('All ordered shapes through nine leaves',total)
