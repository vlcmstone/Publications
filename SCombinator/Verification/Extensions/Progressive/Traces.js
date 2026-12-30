"use strict"
// Run from the extracted package root. Optional large expansion only.
const {original,make,ok}=require("./Adapter.js")
const src=require('fs').readFileSync(process.argv[2]+'/Checks/Identities.js','utf8')
const table=Function(src.split('function patterns')[0]+';return equations().map(t=>t.dups.map(x=>masks(x,new Map())))')()
const bank=table.map(line=>Array.from({length:256},(_,i)=>line.map(c=>{let v=c&(256+i),b=1;while(v){b^=1;v&=v-1}return b}).join('')))
const {L,R,p,calls,commands,A,B,G,front,back,digit,seed,metric,program,channel}=make(original)
const P=id=>metric(id).leaves%2,flags=new Set([8,37,38,39,40,47,48,50])
function play(name){
 let mat,z="",want,stop=Infinity
 let r=(...entries)=>entries.map(e=>[[e,e],[null,null]])
 if(name==="repeat"){mat=r([0,1,1]);want="111";stop=3}
 if(name==="alternate"){mat=r([1,0,1],[0,1,1]);want="010";stop=3}
 if(name==="quiet"){mat=r([0,1,0]);want="1";stop=4}
 if(name==="both"){mat=r([1,0,1],[2,1,1],null);want="01"}
 if(name==="read0"){mat=r(null);z="11111011101010101010101010101111111010101010101010101011111010101010101010101";want=""}
 const ch=channel(program(mat),Array.from(z,Number)),tree=seed(ch)
 let moves=-1,raw="",late=[],near=[],tagTimes=[],seen0=0
 let steps=0,reg=0,prior=0,ns=0,short=0,out=[],local=[],gap=2,len=0,check=[],seen=0,tagEvents=[],stamps=[]
 let segment="",last=0
 function flush(){
 const start=last-segment.length,all=segment,low=Math.max(0,lastRead-start-16)
 const get=d=>+all[at-1-d]
 let at=0
 for(let sig of ["11100111001100110","00011000110011001","11100111001100111","00011000110011000","00011101111"]){
 for(let i=all.indexOf(sig,low);i>=0;i=all.indexOf(sig,i+1)){
 at=i+sig.length
 let end=start+at
 if(end<=lastRead)continue
 if(sig.length===11){if(end>=53738)check.push(end);continue}
 if(sig[15]===sig[16]){short=end;ns++;continue}
 if(prior){if(ns)raw+=ns-1
 let u=ns?0:+sig[0]
 if(u){len=gap===1?len+1:1;gap=0}
 else if(gap<2&&++gap===2){if(len===2||len===3)out.push([end,len-2]);len=0}
 const c=get(0)
 if(end>=53738&&[1698,49537,51395].every(d=>get(d)===c)){
 ok(at>=53738);local.push([end,c^get(53737)])
 const suffix=all.slice(at-53738,at)
 ok(suffix.length===53738)
 const lastBit=+suffix.at(-1)
 if(["00011000110011001","11100111001100110"].includes(suffix.slice(-17))&&[1698,49537,51395].every(d=>+suffix[53737-d]===lastBit))late.push([end,lastBit^+suffix[0]])
 }
 }
 prior=end;ns=0;seen++
 }
 }
 lastRead=last;segment=all.slice(-53738)
 }
 let lastRead=0
 function read(w){
 steps+=w.length;last=steps;segment+=w
 if(last-lastRead>=131072)flush()
 }
 function push(h,x){let cell={h,x};return {b:x.b,l:cell,r:cell,t:null,d:null,e:null}}
 function path(i,v,next){return {i,v,next}}
 function right(x,b,i,v){return {b,r:x.r,d:path(i,v,x.d),e:path(i+1,v,x.e)}}
 function execute(id,z){
 for(;;){
 const [base,w]=commands.get(id)
 for(let i=w.length-1;i>=0;i--){read(bank[1][z.b]);z=push(w[i],z)}
 let t=base===A?0:base===B?1:2
 read(bank[2+t][z.b])
 for(let a=t===0?z.t:t===1?z.d:z.e;a;a=a.next)read(bank[a.i][a.v|(z.b<<(a.i>=38?1:2))])
 const side=t===0?z.l:z.r
 if(!side){
 if(!t)return [false,z]
 ok(t===1&&z.l===null&&z.t.i===9&&!z.t.next)
 read(bank[32][z.b]);read(bank[10][z.t.v|(z.b<<2)])
 return [true,z]
 }
 id=side.h;const x=side.x
 read(bank[5][x.b|((z.b^+(t!==0))<<1)])
 let v=x.b|(z.b<<1),j=9+4*t
 z={...right(t===1?x:z,1^x.b,j+2,v),l:t===0?x.l:z.l,t:path(j,v,t===0?x.t:z.t)}
 }
 }
 let x={r:null,d:null,e:null,b:0}
 for(let h of [...front,...ch.flatMap(b=>digit[b]),...back].reverse())x=push(h,x)
 read(String(1^x.b));read(bank[0][x.b]);read(bank[2][1^x.b]);read(bank[6][(x.b<<1)|((1^x.b)<<2)])
 x=right(x,1^x.b,7,x.b<<1)
 let i=0,wins=0
 for(;;){
 let c=calls[i],tag=c.tag,H=P(c.h),q=i===49?0:P(calls[i+1].p)
 const y=q^1^x.b,k=1^H^y
 read(bank[31][x.b|(q<<4)|(H<<5)|(P(c.q)<<6)])
 if(!c.w.length){
 const t=steps
 read(bank[i===0?45:44][x.b|(q<<4)])
 flush();ok((i===0?prior:short)===t+17)
 if(i===49){ok(ns===3&&steps===short+49&&seen===wins+1);break}
 let u=1^y^k^+(i===0)
 x=right(x,1^x.b^u,38,x.b|(u<<2));i++;continue
 }
 const Y=right(x,y,21,x.b|(q<<4))
 const carrier={...right(Y,k,23,(y<<1)|(H<<5)),l:null,t:null}
 let [win,u]=execute(c.q,carrier)
 read(bank[win?34:33][(y<<1)|(u.b<<2)|(H<<5)])
 const bb=1^y^u.b^+win
 let a={...right(Y,bb,win?29:26,u.b|(y<<1)),l:null,t:null}
 if(flags.has(tag)||original[i][5]!==2)read(String(1^bb))
 if(win&&flags.has(tag))stamps.push([steps,tag])
 if(tag===8)read(String(1^bb))
 let [pos,v]=execute(c.w[0],a);ok(!pos&&v.b===(1^bb))
 read(bank[win?28:25][u.b|(y<<1)|(v.b<<2)])
 if(win){wins++;if(tag===50&&++moves===stop)break;if(tag===33||tag===63)tagEvents.push([steps+27,+(tag===63)]);x=v;i=0}
 else{read(bank[35][x.b|(v.b<<2)|(q<<4)]);x=right(x,1^x.b^v.b,38,x.b|(v.b<<2));i++}
 }
 const commit=isFinite(stop)?null:steps
 if(commit)read("0000111011111101111111110")
 flush()
 ok(local.map(e=>e[1]).join("")===want&&JSON.stringify(local)===JSON.stringify(tagEvents))
 ok(JSON.stringify(late)===JSON.stringify(local))
 ok(commit?check.join()===(commit+12).toString():!check.length)
 if(name==="read0")ok(raw==="110100000000001110000000000110000000000"&&commit===1774632704)
 return {name,ch:ch.join(""),leaves:metric(tree).leaves,steps,commit,seen,check,local,raw,stamps}
}
for(let name of process.argv.slice(3)){
 const actual=play(name),ref=require("./Traces.json").find(t=>t.name===name)
 ok(JSON.stringify(actual)===JSON.stringify(ref));console.log(JSON.stringify(actual))
}