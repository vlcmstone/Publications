"use strict"
// Independent binary machine with right-exclusive frontier, checked at every dispatch.
const read=f=>require("fs").readFileSync(__dirname+"/../Extensions/Producer/"+f,"utf8")
const ok=(b,...m)=>{if(!b)throw Error(m.join(' '))}
let bits=Array.from(read("Compact.hex").replace(/\s/g,''),x=>parseInt(x,16).toString(2).padStart(4,'0')).join('')
let re=/1|0([01])0([01])((?:0[01])*)1/y,T=[]
for(let i=0;i<3312;i++){
 let [,w,d,a]=re.exec(bits),q=a?a.replace(/0(.)/g,'$1'):''
 ok(!q||q.startsWith('1'));let t=w==null?null:[+w,d==='1'?1:-1,parseInt(q||'0',2)]
 if(i%2)ok(String(t)===String(T.at(-1)))
 else {ok(!t||t[2]<828);T.push(t)}
}
ok(re.lastIndex===66552&&bits.length===66552)
const pair=x=>x.replace(/./g,x=>'1'+x),lit=x=>pair("1101"+"0".repeat(9)+("1"+x).replace(/./g,x=>"011"+x+"0".repeat(9)))
let steps=0,cuts=0,halts=0,cases=0
function go(prog,x,limit){
 let v='',pos=[]
 for(let a of prog){pos.push(v.length);v+=a?'1'+a[0]+a[1]+(a[2]==null?'00':'1'+a[2])+'1'.repeat(a[3])+'0':'0'}
 v+='1'
 let z=lit('0'.repeat(v.length)+'1'+v+x)+'011',orig=40000,a=new Uint8Array(80000),h=orig,hi=h+z.length,Q=0,H=0,q=0,tape=[...pair(x)].map(Number),out='',sent='',n=0,m=0,close=-1
 a.set([...z].map(Number),h);cases++
 for(;;){
 if(Q===96&&h===orig-2){
 cuts++;ok(sent===out&&hi===orig+z.length+out.length,'send',cases,m)
 for(let i=0;i<Math.max(H+1,tape.length,v.length,out.length)+2;i++){
 let fields=[+(i===0),+(pos[2*q]===i),+(H===i),tape[i]||0,0,+(v[i]||0),+(i<out.length),+(out[i]||0)]
 for(let j=0;j<8;j++)ok(fields[j]===a[orig-8*i-j],cases,m,i,j)
 }
 ok(a.slice(orig+1,hi).join('')==='0'.repeat(z.length-3)+'1'+'0'.repeat(out.length)+'1','gap')
 if(m===limit)break
 let r=prog[2*q+(tape[H]||0)]
 if(r){tape[H]=r[0];H=Math.max(0,H+2*r[1]-1);if(r[2]!=null)out+=r[2];q=r[3];m++}
 }
 if(Q===508&&h===orig-1)close=n
 let r=T[2*Q+a[h]]
 if(!r){
 ok(!prog[2*q+(tape[H]||0)]&&out===sent&&close>=0,'halt')
 let l=out.length
 ok(h===orig-8*l-8-26*(l+2)&&a.slice(h,hi).join('')===lit(out)+'01'+'0'.repeat(8*l+4+z.length)+'1'+'0'.repeat(l)+'1','drain')
 ok(n-close===34*l*l+100*l+85);halts++;break
 }
 if(h===hi){sent+=r[0];hi++;ok(out===sent)}
 a[h]=r[0];h+=r[1];Q=r[2];ok(++n<15000000&&h>=0&&h<=hi&&hi<a.length)
 }
 steps+=n
}
for(let j=1;j<=32;j++)go([[1,1,0,1],[0,1,1,1],[1,1,null,2],[0,1,0,2],[1,0,1,3],[0,0,0,3],null,null],j.toString(2).slice(1),5)
go([null,null],'',1)
go([[1,0,1,0],[0,0,0,0]],'',80)
go([[0,1,0,0],[1,1,1,0]],'00100',80)
go([[1,0,1,0],[1,0,null,0]],'',128)
console.log({cases,halts,cuts,steps})
