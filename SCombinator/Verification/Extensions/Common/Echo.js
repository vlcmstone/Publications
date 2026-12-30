"use strict"
// Question: does an aligned log implement the complete port using only L/R?
// One fixed echo machine for all finite inputs. No pre-filled log.
const {program,channel}=require(process.argv[2]+"/Checks/Builder.js")
const ok=x=>{if(!x)throw Error("port")}
const B=b=>"011"+b+"0".repeat(9),head="1101"+"0".repeat(9)
const lit=w=>head+B(1)+[...w].map(B).join(""),pairs=w=>w.replace(/./g,b=>"1"+b)
function compile(){
 const script="01",loop=-1
 let rows=[],labels=new Map(),seq=0
 const name=()=>"@"+(++seq)
 const add=(l,f)=>{ok(!labels.has(l));labels.set(l,rows.length);rows.push([f(0),f(1)])}
 const walk=(l,n,t)=>{while(n){let d=+(n>0);n+=d?-1:1;let u=n?name():t;add(l,b=>[u,b,d]);l=u}}
 const go=(l,d,t,w)=>add(l,b=>[t,w??b,d])
 // Initial F2 columns. Reset the two log fields, keeping the data in offsets 0..22.
 walk("boot",23,"probe")
 go("probe",1,"clear24",0);go("clear24",1,"clear25",0);go("clear25",1,"control",0)
 add("control",b=>b?["advance",1,1]:["back",0,0]);walk("advance",22,"probe")
 walk("back",-2,"mark");go("mark",1,"pos",1);go("pos",1,"dispatch")
 // Seek the first blank column, skip the header and sentinel, then
 // distinguish a pending input digit from a processed one or the delimiter.
 walk("dispatch",-25,"left")
 add("left",v=>v?["prev",1,0]:["skip",0,1])
 walk("prev",-25,"left");walk("skip",77,"at")
 add("at",v=>v?["toFlag",1,1]:["s2",0,0]);walk("toFlag",21,"flag")
 add("flag",v=>v?["take",0,0]:["advanceBit",0,1])
 walk("advanceBit",3,"at");walk("take",-14,"data")
 add("data",v=>["back"+v,v,1])
 for(let b of [0,1]){
 walk("back"+b,15,"origin"+b)
 add("origin"+b,v=>["ori"+b+v,v,1])
 walk("ori"+b+0,25,"origin"+b);walk("ori"+b+1,1,"s"+b)
 }
 for(let i=0;i<script.length;i++){
 let a="s"+i,n="dispatch",b=script[i]
 if(b==="-"){walk(a,-1,a+"t");walk(a+"t",1,n);continue}
 // h at 25. Insert newest in first column. Carry displaced digit left.
 for(let c of [0,1]){
 let k=a+"c"+c
 add(k,p=>[k+p,1,0])
 add(k+"0",v=>[a+"ret",c,0])
 add(k+"1",v=>[k+"old"+v,c,0])
 for(let v of [0,1])walk(k+"old"+v,-24,a+"c"+v)
 }
 // Entry alias implemented by a stay, expanded left then right.
 walk(a,-1,a+"i");walk(a+"i",1,a+"c"+b)
 add(a+"ret",v=>[a+(v?"there":"more"),v,1])
 walk(a+"more",25,a+"ret");walk(a+"there",4,a+"guard")
 add(a+"guard",v=>[a+(v?"send":"guard"),0,1])
 go(a+"send",0,a+"restore",+b);go(a+"restore",1,a+"reset",0)
 go(a+"reset",0,a+"home",1);add(a+"home",v=>[v?a+"sep":a+"home",v,0])
 go(a+"sep",0,n,0)
 }
 if(loop<0){
 const start="s"+script.length
 add(start,p=>[p?"value":"dummy",0,0])
 add("value",v=>["write"+v,1,0]);go("dummy",0,"sentinel",1)
 function emit(l,w,t){for(let b of [...w].reverse()){let u=name();go(l,0,u,+b);l=u}
 // Redirect last move without any extra step.
 for(let e of rows.at(-1))e[0]=t}
 for(let b of [0,1])emit("write"+b,pairs(B(b)).slice(0,24),start)
 emit("sentinel",pairs(B(1)).slice(0,24),"header");emit("header",pairs(head),"bounce")
 go("bounce",1,"halt");add("halt",()=>null)
 }
 return rows.map(r=>r.map(e=>{if(!e)return [null,null];ok(labels.has(e[0]));let t=[labels.get(e[0]),e[1],e[2]];return [t,t]}))
}
function run(x){
 let script=x,loop=-1,cycles=1
 let M=fixed,p=code,z=pairs(lit(x))+"011",m=2*p.length+1+z.length
 let t=[...z].map(Number),i=0,q=0,w="",events=[],moves=0,base=z.length-2,raw=null
 while(moves<2000000){
 let e=M[q][t[i]||0][0]
 if(!e){ok(loop<0);raw="";let j=i;while(t[j]){raw+=t[j+1]||0;j+=2}
 ok(t[j]===0&&j===base-1&&raw===lit(w)&&w===script.replaceAll("-",""));break}
 let [u,b,d]=e
 if(i===t.length){
 let log="";for(let j=base-2;t[j]===1;j-=26)log=t[j-1]+log
 ok(log===w+b);ok(i===base+2+w.length);w+=b;events.push(moves+1)}
 t[i]=b;i+=2*d-1;if(i<0){t.unshift(0);i=0;base++}q=u;moves++
 if(loop>=0&&moves>=cycles)break
 }
 ok(moves<2000000)
 return {script,loop,x,cycles,states:M.length,file:p.length,nodes:1315029+648*m,moves,events,w,raw}
}
const fixed=compile(),code=program(fixed)
const trials=[...new Set(["", "0","1","00","01","10","11","000","100","101","110","111","0000","1000","00100",...Array.from({length:256},(_,i)=>(i+256).toString(2).slice(1)),...["0","1","01"].map(s=>s.repeat(25)),"1"+"0".repeat(50)])]
let runs=trials.map(run)
console.log(JSON.stringify({tests:runs.length,states:fixed.length,file:code.length,moves:runs.reduce((a,t)=>a+t.moves,0),cases:runs.slice(0,15).concat(runs.slice(-4))}))
