// Independent reader. No compiler, transition generator or source simulator imported.
const hex=require('fs').readFileSync(__dirname+'/Universal.hex','utf8').replace(/\s/g,'')
const check=(x)=>{if(!x)throw Error('interpreter invariant')}
const bits=[...hex].map(x=>parseInt(x,16).toString(2).padStart(4,'0')).join('')
let i=0,rows=[]
function read(){
 if(bits[i++]==='1')return null
 const w=+bits[i++],s=i
 while(bits[i]==='0')i+=2
 check(i>s&&bits[i]==='1')
 let q=0
 for(let k=s+3;k<i;k+=2)q=q*2+Number(bits[k])
 i++
 return [2*q+Number(bits[s+1]),w]
}
while(i<bits.length){
 let a=read(),b=read()
 check(JSON.stringify(a)===JSON.stringify(b))
 rows.push(a)
}
check(i===433344&&rows.length===8042&&rows.every(a=>!a||a[0]<8042))
const block=b=>'011'+b+'000000000'
const frame=w=>('1101000000000'+block(1)+[...w].map(block).join('')).replace(/./g,'1$&')
function test(y){
 // Indexed chain reads blank, stays at the clamped end, writes zero.
 let v=[...y].map((b,k)=>'1001'+b+'1'.repeat(k+1)+'00').join('')+'001'
 const z=frame('0'.repeat(v.length)+'1'+v)+'011'
 const tape=new Set()
 ;[...z].forEach((b,k)=>{if(+b)tape.add(k)})
 let p=0,q=0,r=z.length,n=0,w='',events=[]
 const at=k=>+tape.has(k)
 while(true){
  let a=rows[2*q+at(p)]
  if(!a)break
  check(++n<=10000000)
  let [u,b]=a
  if(p===r){r++;w+=b;events.push(n)}
  if(b)tape.add(p);else tape.delete(p)
  p+=u%2?1:-1;q=u>>1
 }
 let end=z.length-3,word=frame(y)
 check(w===y&&p===end-word.length&&[...word].every((b,k)=>+b===at(p+k)))
 check(r===z.length+y.length&&at(end)===0&&at(end+1)&&at(r-1))
 for(let k=end+2;k<r-1;k++)check(!at(k))
 return {y,n,events,p}
}
console.log(JSON.stringify(['','0','1','01','00','101','0000','1000','01010','11111'].map(test)))
