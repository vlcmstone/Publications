"use strict"
const {verify,decode}=require('./Check.js'),read=f=>require('fs').readFileSync(__dirname+'/'+f,'utf8')
const hex=read('Compact.hex'),spec=read('Scan.txt'),M=JSON.parse(read('Map.json')),T=decode(hex)
function assert(x,k){if(!x)throw Error(k)}
const {witness,...certificate}=verify(hex,spec,M)
const paired=x=>x.replace(/./g,b=>'1'+b),frame=x=>paired('1101000000000'+('1'+x).replace(/./g,b=>'011'+b+'000000000'))
function run(m,x,limit=Infinity,dirty=null){
 let v=m.map(a=>a?'1'+a[1]+a[2]+(a[3]==null?'00':'1'+a[3])+'1'.repeat(a[0])+'0':'0').join('')+'1'
 let ini=frame('0'.repeat(v.length)+'1'+v+x)+'011'
 let mem=[...paired(x)].map(Number),out='',p=0,H=0,i=0
 while(i<limit&&m[2*p+(mem[H]||0)]){
  let [q,w,d,e]=m[2*p+(mem[H]||0)];p=q;mem[H]=w;H=Math.max(0,H+2*d-1);if(e!=null)out+=e;i++
 }
 let t=new Uint8Array(200000),o=100000,h=o,right=o+ini.length,q=0,cnt=0,got='',cuts=0,start=-1
 t.set([...ini].map(Number),o)
 if(dirty!==null){
  out=got=dirty;right+=out.length;t.fill(1,0,o);t.fill(0,o+1,right)
  t[o+ini.length-2]=t[right-1]=1
  for(let j=0;j<=out.length;j++){t[o-8*j]=+(j===0);t[o-8*j-6]=+(j<out.length);t[o-8*j-7]=+(out[j]==='1')}
  h=o-1;q=M.erase1
 }
 for(;;){
  if(q===M.head&&h===o-2&&t[o]&&cnt>0){ // check against separate prefix cases below
   if(++cuts===limit+1)break
  }
  if(q===M.erase1&&h===o-1)start=cnt
  let a=T[2*q+t[h]];if(!a)break
  let [w,d,u]=a
  if(h===right){got+=w;right++;assert(out.startsWith(got),'event')}
  t[h]=w;h-=d;q=u;cnt++;assert(h>=0&&right<t.length&&cnt<20000000,['budget',i,v.length,x,h,q,out,got,cnt])
 }
 assert(got===out,'word')
 const r=out.length
 if(limit===Infinity){
  assert(h-o===-(8*r+8+26*(r+2))&&right===o+ini.length+r,'position')
  assert(t.slice(h,right).join('')===frame(out)+'01'+'0'.repeat(8*r+7+ini.length-3)+'1'+'0'.repeat(r)+'1','suffix')
  assert(cnt-start===34*r*r+100*r+85,[cnt-start,r,start])
 }else assert(cuts===limit+1&&T[2*q+t[h]],'cut')
 return {machine:m,input:x,output:got,steps:cnt,position:h-o}
}
let full=JSON.parse(read('Full.json')),sum=0
for(let a of full){let b=run(a.machine,a.input);assert(JSON.stringify(a)===JSON.stringify(b),'Full');sum+=b.steps}
let cases=[]
for(let n=0;n<=4;n++)for(let j=0;j<2**n;j++)cases.push(n?j.toString(2).padStart(n,'0'):'')
let dirty=['0','1','01','10'].map(x=>run([null,null],'',Infinity,x.repeat(128)).steps)
let finite=cases.map((y,i)=>run([...y].flatMap((b,j)=>Array(2).fill([j+1,j%2,j%3?1:0,+b])).concat(null,null),i%2?'00100':''))
// state 0 jumps to 2, then to 1, which changes a zero to one at the clamped boundary
finite.push(run([[2,1,0,0],[2,1,0,0],[1,1,0,1],null,[1,0,0,null],[1,0,0,null]],''))
const pair=a=>[a,a]
let prefixes=[pair([0,0,0,null]),pair([1,1,1,0]).concat(pair([1,1,1,null])),pair([1,0,1,1]).concat(pair([0,1,0,null])),pair([0,1,0,0])].map(m=>run(m,'01',32))
let rejected=[]
function bad(k,h=hex,s=spec,m=M){try{verify(h,s,m)}catch(e){rejected.push([k,String(e)]);return}throw Error(k)}
let bits=hex.replace(/\s/g,'').replace(/./g,c=>parseInt(c,16).toString(2).padStart(4,'0'))
let records=bits.match(/1|0[01]0[01](?:0[01])*1/g)
for(let k of ['send0','send1','land','mark']){
 let a=records.slice()
 for(let j of [4*M[k],4*M[k]+1])a[j]=a[j][0]+(1-a[j][1])+a[j].slice(2)
 bad('write '+k,a.join('').replace(/..../g,s=>parseInt(s,2).toString(16)))
}
bad('copy','9'+hex.slice(1));bad('entry',hex,spec,{...M,boot:1})
bad('send',hex,spec.replace('send0 0,1','send0 1,1'))
bad('stop',hex,spec.replace('end ! !','end ! -'))
bad('crossing',hex,spec.replace('mark,248','mark,24'))
bad('direction',hex,spec.replace('1,-1,init','1,1,init'))
console.log(JSON.stringify({certificate,dirty,full:full.length,sum,finite:finite.map(a=>[a.output,a.steps]),prefixes,rejected}))
