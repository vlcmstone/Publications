"use strict"
const S=0,X=1,A=(x,...y)=>y.reduce((a,b)=>[a,b],x),D=x=>A(S,A(S,x)),T=[S,S],F=[T,S],W=D(T),base=D(A(S,A(S,T,S),S))
for(let [n,k,key,res] of [[25,10,W,[S,[W,X]]],[22,11,[S,F],[S,A(S,F,X)]]]){
 let t=A(base,key,X),steps=[]
 for(let i=0;i<n;i++){
 let a=[];while(Array.isArray(t)){a.unshift(t[1]);t=t[0]}
 if(t!==0||a.length<3)throw Error('short')
 let [f,g,z,...rest]=a;steps.unshift('L'.repeat(rest.length))
 t=A(f,z,[g,z],...rest)
 }
 let p='L'.repeat(k),good=[]
 for(let i=0;i<k;i++)t=t[0]
 if(JSON.stringify(t)!==JSON.stringify([X,res]))throw Error('frame')
 for(let [i,h] of steps.entries()){
 if(p.startsWith(h)){let w=p.slice(h.length);p=h+(w.length<2?'':({LL:'LLR',LR:'R',RL:'LR',RR:'R'})[w.slice(0,2)]+w.slice(2))}
 if(!p.includes('R'))good.unshift(n-1-i)
 }
 if(String(good)!==String([0,1,2,3,4,n===25?11:10]))throw Error('marks');console.log(n,k,good)
}