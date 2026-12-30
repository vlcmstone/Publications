"use strict"
// node Small.js "$R" empty 0 1 01 10 00 00100
const {make,original,ok}=require("../Experiments/Probe.js")
const src=require('fs').readFileSync(process.argv[2]+'/Checks/Identities.js','utf8')
const table=Function(src.split('function patterns')[0]+';return equations().map(t=>t.dups.map(x=>masks(x,new Map())))')()
const bank=table.map(line=>Array.from({length:256},(_,i)=>line.map(c=>{let v=c&(256+i),b=1;while(v){b^=1;v&=v-1}return b}).join('')))
const {L,R,p,calls,commands,A,B,G,front,back,digit,seed,metric,program,channel}=make(original)
const P=id=>metric(id).leaves%2,flags=new Set([8,37,38,39,40,47,48,50])
function play(w){
 let lit='1101'+'0'.repeat(9)+[...'1'+w].map(b=>'011'+b+'0'.repeat(9)).join('')
 let z=lit.replace(/./g,b=>'1'+b)+'0'
 // Seek the separator. Write the prescribed bits beyond it. Retrace.
 let rows=[],add=f=>rows.push([0,1].map(b=>{let e=f(b);return [e,e]}))
 let k=2+w.length*2-1
 if(w){
 add(b=>[b?1:2,b,1]);add(b=>[0,b,1])
 for(let i=0;i<w.length;i++)add(b=>b?null:[3+i,+w[i],+(i<w.length-1)])
 for(let i=0;i<w.length-1;i++)add(b=>[3+w.length+i,b,0])
 add(b=>b?null:[k+1,0,0])
 add(b=>[k+2,b,0]);add(b=>b?[k+1,1,0]:[k+3,0,1])
 add(b=>[k+4,b,1])
 }
 add(()=>null)
 let mat=rows,q0=0,index=0,tape=[...z].map(Number),obs="",moves=0
 for(;;){
 let e=mat[q0][tape[index]||0][0];if(!e)break
 if(index===tape.length)obs+=e[1]
 tape[index]=e[1];q0=e[0];index+=2*e[2]-1
 if(index<0){tape.unshift(0);index=0}
 ok(++moves<10000)
 }
 ok(obs===w&&tape.slice(index,index+z.length).join("")===z)
 const ch=channel(program(mat),Array.from(z,Number)),tree=seed(ch)
 return {w,mat,z,moves,file:program(mat).length,channel:ch.join(""),leaves:metric(tree).leaves,nodes:metric(tree).nodes,hash:metric(tree).hash,raw:lit,expected:obs}
}
for(let s of process.argv.slice(3))console.log(JSON.stringify(play(s==='empty'?'':s)))