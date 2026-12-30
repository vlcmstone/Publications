"use strict"
const {original,make,ok}=require("../Extensions/Progressive/Adapter.js")
const {seed,channel,program,L,R,metric}=make(original)
const name=process.argv[2], machines={halt:[null],repeat:[[0,1,1]],zero:[[0,0,1]],both:[[1,0,1],[2,1,1],null],left:[[0,0,0]],silent:[[0,0,0]]}
const mat=machines[name].map(e=>[[e,e],[null,null]])
const ch=channel(program(mat),name==="silent"?[0]:[]),x=seed(ch)
const ref=require("../Extensions/Progressive/Traces.json").find(t=>t.name===name)
if(ref)ok(ref.ch===ch.join(""))
console.log(name,x,L.length,ch.join(""),metric(x).leaves)
console.log(L.slice(2).map((l,i)=>l+" "+R[i+2]).join("\n"))
