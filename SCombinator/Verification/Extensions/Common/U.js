"use strict"
// A fixed binary single-tape universal event interpreter. Positive offsets go left.
function universal(){
 const names=[],table=[],ids=new Map()
 function add(k,f){if(ids.has(k))throw Error(k);ids.set(k,names.length);names.push(k);table.push([f(0),f(1)])}
 const R=26
 function step(delta,to,w,event=null){return [delta,to,w,event]}
 const go=(d,t,w)=>step(d,t,w)
 function walk(k,delta,t){add(k,b=>go(delta,t,b))}
 function find(k,t){add(k,b=>b?go(0,t,b):go(R,k,b))}
 function home(k,f,t){walk(k,-f,k+"0");add(k+"0",b=>b?go(0,t,b):go(-R,k+"0",b))}
 // columns: origin, program, PC, unary jump cursor, tape head, tape bit
 // Offset 0 is rightmost. Clear fields 0..12, preserve 18 (payload) and 25 (control).
 const set=(k,d,t,v)=>add(k,b=>go(d,t,v))
 walk("boot",-13,"wipe12")
 for(let j=12;j>=0;j--)set("wipe"+j,-1,j?"wipe"+(j-1):"boundary",0)
 add("boundary",b=>b?go(-13,"wipe12",1):go(3,"origin",0))
 set("origin",2,"pcInit",1);set("pcInit",2,"headInit",1);set("headInit",3,"destInit",1)
 set("destInit",16,"far",1)
 add("far",b=>b?go(R,"far",1):go(-3*R-14,"countInit",0))
 set("countInit",7,"prefix",1)
 add("prefix",b=>b?go(-R-10,"sourceInit",1):go(-8,"unit",0))
 set("unit",8-R,"prefix",1)
 set("sourceInit",-6,"unaryHome",1)
 function toMark(k,offset,t){
 add(k,b=>b?go(offset-2,k+"Search",1):go(-R,k,0))
 find(k+"Search",t)
 }
 toMark("unaryHome",11,"testCount")
 add("testCount",b=>go(-1,"remaining",0))
 add("remaining",b=>b?go(1-R,"countNext",0):go(-8,"rehome",0))
 set("countNext",-9,"takeP",1)
 toMark("takeP",8,"popP")
 // Return destination cursor to the origin at the end of the program.
 toMark("rehome",9,"dropDest");set("dropDest",-7,"firstDest",0)
 add("firstDest",b=>b?go(7,"startX",1):go(-R,"firstDest",0))
 set("startX",3,"emptyX",1)
 add("emptyX",b=>b?go(-10,"cycle",0):go(-10,"takeX",0))
 toMark("takeX",8,"popX")
 for(let mode of ["P","X"]){
 set("pop"+mode,10,"get"+mode,0)
 add("get"+mode,b=>go(-16,"last"+mode+b,b))
 for(let b of [0,1]){
 let k=mode+b
 add("last"+k,v=>v?go(10,"eof"+k,1):go(6-R,"nextSrc"+k,0))
 set("nextSrc"+k,-6,"dest"+k,1)
 set("eof"+k,-10,"dest"+k,1)
 toMark("dest"+k,9,"put"+k+"d")
 if(mode==="P"){
 set("put"+k+"d",-6,"store"+k,0);set("store"+k,R+6,"advance"+k,b)
 set("advance"+k,-7,"unaryHome",1)
 }else{
 set("put"+k+"d",-2,"pair"+k,0);set("pair"+k,R,"store"+k,1)
 set("store"+k,R+2,"advance"+k,b);set("advance"+k,-7,"backX"+k,1)
 add("backX"+k,v=>v?go(10,"emptyX",1):go(-R,"backX"+k,0))
 }
 }
 }
 walk("cycle",4,"head");find("head","read");walk("read",1,"data")
 add("data",b=>go(0,"back"+b,b))
 for(let a of [0,1]){
 home("back"+a,5,"at"+a);walk("at"+a,2,"pc"+a);find("pc"+a,"pcfound"+a)
 add("pcfound"+a,b=>go(-1,a?"skipRead":"select",0))
 }
 function skip(k,t){
 add(k,b=>b?go(5*R,k+"run",b):go(R,t,b))
 add(k+"run",b=>go(R,b?k+"run":t,b))
 }
 skip("skipRead","select")
 add("select",b=>b?go(R,"write",b):go(0,"finish",0))
 // Halt. The origin is at field 2. Start at its log mark.
 home("finish",1,"convert")
 walk("convert",-2,"present")
 add("present",b=>go(1,b?"val":"sentinel",0))
 add("val",b=>go(1,"block"+b,1));set("sentinel",1,"dummy",1)
 const B=b=>"011"+b+"0".repeat(9)
 function rest(k,word,to,cut){
 let v=[...word.replace(/./g,b=>"1"+b)].reverse().slice(cut)
 v.forEach((b,i)=>set(i?k+i:k,1,i+1===v.length?to:k+(i+1),+b))
 }
 rest("dummy",B(1),"header",2)
 rest("header","1101"+"0".repeat(9),"land",0)
 for(let b of [0,1])rest("block"+b,B(b),"present",2)
 walk("land",-1,"end");add("end",()=>null)
 add("write",b=>go(R,"dir"+b,b))
 for(let w of [0,1]){
 add("dir"+w,b=>go(R,"event"+w+b,b))
 for(let d of [0,1]){
 let key="event"+w+d
 add(key,b=>go(R,key+b,b))
 for(let e of [0,1])add(key+e,b=>go(R+2,"cursor"+w+d+(e?b:2),b))
 for(let e of [0,1,2]){
 const k=""+w+d+e
 add("cursor"+k,b=>go(0,"home"+k,1))
 home("home"+k,3,"seek"+k);walk("seek"+k,4,"place"+k);find("place"+k,"remove"+k)
 add("remove"+k,b=>go(1,"put"+k,0))
 add("put"+k,b=>go(-5,"origin"+k,w))
 add("origin"+k,b=>go(4+(d||!b?(d?R:-R):0),"mark"+e,b))
 }
 }
 }
 for(let e of [0,1,2]){
 add("mark"+e,b=>go(0,"rewind"+e,1))
 home("rewind"+e,4,e===2?"initialize":"entry"+e)
 if(e===2)continue
 walk("entry"+e,-2,"carry"+e+e)
 for(let c of [0,1]){
 let k="carry"+e+c
 add(k,b=>go(1,k+b,1))
 set(k+"0",1,"returnLog"+e,c)
 add(k+"1",b=>go(R-1,"carry"+e+b,c))
 }
 add("returnLog"+e,b=>b?go(-5,"guard"+e,1):go(-R,"returnLog"+e,0))
 add("guard"+e,b=>go(-1,b?"send"+e:"guard"+e,0))
 add("send"+e,b=>step(1,"return",e,e))
 }
 add("return",b=>go(-1,"reset",0))
 add("reset",b=>go(1,"corridor",1))
 add("corridor",b=>go(b?4:1,b?"initialize":"corridor",b))
 walk("initialize",2,"initPC");add("initPC",b=>go(1,"seekCursor",1))
 find("seekCursor","consume");add("consume",b=>go(-2,"unary",0))
 add("unary",b=>b?go(R+2,"renew",1):go(0,"done",0))
 home("done",1,"cycle")
 add("renew",b=>go(0,"restart",1));home("restart",3,"pcStart")
 walk("pcStart",2,"pcSeek");find("pcSeek","pcOld");add("pcOld",b=>go(-1,"skip0",0))
 skip("skip0","skip1");skip("skip1","set");walk("set",1,"new")
 add("new",b=>go(0,"again",1));home("again",2,"fresh")
 walk("fresh",3,"seekCursor")
 // Expand moves using shared chains. A stationary transition goes left and back.
 const rows=table.map(()=>[null,null]),memo=new Map()
 function chain(n,t){
 if(n===0)return t
 let key=n+","+t
 if(memo.has(key))return memo.get(key)
 let j=rows.length;memo.set(key,j);rows.push(null)
 let u=chain(n-Math.sign(n),t)
 rows[j]=[0,1].map(b=>[u,b,+(n<0),null]);return j
 }
 table.forEach((r,j)=>r.forEach((s,b)=>{
 if(!s)return
 let [d,t,w,e]=s;if(!ids.has(t))throw Error(t)
 rows[j][b]=[chain(d-(d<0?-1:1),ids.get(t)),w,+(d<0),e]
 }))
 return rows
}

const B=b=>"011"+b+"0".repeat(9),lit=w=>"1101"+"0".repeat(9)+[..."1"+w].map(B).join(""),pairs=w=>w.replace(/./g,b=>"1"+b)
function encode(M,x){
 let v=M.flat().map(a=>a?"1"+a[1]+a[2]+(a[3]==null?"00":"1"+a[3])+"1".repeat(a[0])+"0":"0").join("")+"1"
 return pairs(lit("0".repeat(v.length)+"1"+v+x))+"011"
}
module.exports={universal,encode,lit,pairs}
