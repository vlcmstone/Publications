"use strict"
// Standalone open-column check. No input from a trace or Lean.
// Application nodes carry the set of offsets whose entire spine was
// marked at that date and whose mark survives here.
const S=null, app=(a,b,m=0)=>({a,b,m}), U=a=>app(S,a), D=a=>U(U(a)), T=U(S), F=app(T,S), W=D(T)
const body=app(app(S,app(app(S,T),S)),S), X="x"
function paint(x,j){
 if(!x||x===X)return x
 return app(paint(x.a,j),x.b,x.m|(1<<j))
}
function step(t,j){
 t=paint(t,j)
 const fields=[]
 while(t&&t!==X){fields.push(t); t=t.a}
 if(t!==S||fields.length<3)throw Error("hole inspected")
 const f=fields.pop().b,g=fields.pop().b,r=fields.pop(),x=r.b,m=r.m
 let u=app(app(f,x,m),app(g,x,m),m)
 while(fields.length){let y=fields.pop();u=app(u,y.b,y.m)}
 return u
}
function equal(a,b){return a===b||!!(a&&b&&a!==X&&b!==X&&equal(a.a,b.a)&&equal(a.b,b.b))}
for(const [name,n,k,res,expected] of [["B",25,W,U(app(W,X)),[0,1,2,3,4,11]],["G",22,U(F),U(app(app(S,F),X)),[0,1,2,3,4,10]]]){
 let t=app(app(D(body),k),X)
 for(let i=0;i<n;i++)t=step(t,i)
 let suffix=0
 while(t&&t!==X&&!equal(t,app(X,res))){t=t.a;suffix++}
 if(!t||t===X)throw Error("return")
 const marks=Array.from({length:n},(_,i)=>i).filter(i=>t.m&(1<<i))
 if(String(marks)!==String(expected))throw Error(String(marks))
 let count=0
 for(let j=0;j<n;j++){
   if(n-j<=19||marks.includes(j)){count++;continue}
   if(!(j===5&&n===25&&marks.includes(j+6)&&6+n-(j+7)===19))throw Error("miss")
   count++
 }
 console.log(name,{suffix,marks,count})
}
