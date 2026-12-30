"use strict"
// No generator. Interpret the three columns of the normative scan program.
function decode(hex){
 const ok=x=>{if(!x)throw Error('encoding')}
 const h=hex.replace(/\s/g,'')
 ok(/^[0-9a-f]{16638}$/.test(h))
 const s=h.replace(/./g,c=>parseInt(c,16).toString(2).padStart(4,'0'))
 let i=0
 function bit(){ok(i<s.length);return +s[i++]}
 function record(){
  if(bit())return null
  let w=bit();ok(!bit());let d=1-2*bit(),q=0,n=0
  while(!bit()){let b=bit();ok(n++||b);q=q*2+b;ok(q<828)}
  return [w,d,q]
 }
 let t=Array.from({length:1656},()=>{let u=record();ok(String(u)===String(record()));return u})
 ok(i===s.length);return t
}
function verify(hex,program,map){
 const T=decode(hex),rows=new Map(),M=new Map([['boot',0]]),seen=new Set()
 let checks=0,arcs=0,forced=0,stops=0
 function need(x,k){if(!x)throw Error(k)}
 for(let l of program.trim().split('\n')){
  const [k,a,b,...rest]=l.split(' ')
  need(!rows.has(k)&&b&&!rest.length,k);rows.set(k,[a,b])
 }
 for(let [k,q] of M){
  const row=rows.get(k);need(row&&row.join('')!=='--',k)
  for(let b of [0,1]){
   const e=row[b];if(e==='-')continue
   if(k==='end'){need(e==='!'&&T[2*q+b]===null,k);stops++;continue}
   const [w,d,t,z='']=e.split(',')
   need(+d&&Number.isInteger(+d)&&Math.abs(+d)<=40&&/^[01]$/.test(w)&&/^[1-8]*$/.test(z),k)
   let p=q;arcs++
   for(let j=0;j<Math.abs(d);j++){
    need(!j||p!==96&&p!==508,'cut alias');let next
    const zero=j>0&&z.includes(String(j%8||8))
    if(zero)forced++
    for(let x of j?(zero?[0]:[0,1]):[b]){
     const r=T[2*p+x];checks++;seen.add(2*p+x)
     need(r&&r[0]===(j?x:+w)&&r[1]===Math.sign(d)&&(next==null||next===r[2]),[k,b,j,p,x])
     next=r[2]
    }
    p=next
   }
   need(!M.has(t)||M.get(t)===p,k+' -> '+t);M.set(t,p)
  }
 }
 need(stops===2&&rows.size===M.size,'coverage')
 need(M.get('head')===96&&M.get('erase1')===508&&[...M.values()].filter(p=>p===96||p===508).length===2,'cuts')
 const witness=Object.fromEntries(M)
 if(map)need(JSON.stringify(map)===JSON.stringify(witness),'map')
 return {entries:M.size,arcs,checks,forced,stops,live:seen.size,witness}
}
module.exports={verify,decode}
if(require.main===module){
 let read=f=>require('fs').readFileSync(__dirname+'/'+f,'utf8')
 let {witness,...stats}=verify(read('Compact.hex'),read('Scan.txt'),JSON.parse(read('Map.json')))
 console.log(stats)
}