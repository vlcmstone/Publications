"use strict"
// Standalone audit. No dependency on Check.js or the optimizer.
const read=k=>require('fs').readFileSync(__dirname+'/'+k,'utf8')
function ok(x,...why){if(!x)throw Error(why.join(' '))}
let bits=read('Compact.hex').replace(/\s/g,'').replace(/./g,c=>parseInt(c,16).toString(2).padStart(4,'0'))
let T=[],re=/1|0([01])0([01])((?:0[01])*)1/y
for(let i=0;i<3312;i++){
 let [,w,d,a]=re.exec(bits),digits=a?a.replace(/0(.)/g,'$1'):'',q=parseInt(digits||'0',2)
 ok(q<828&&(!digits||digits[0]==='1'),'target',i)
 let r=w==null?null:[+w,d==='1'?-1:1,q]
 if(i%2)ok(String(T.at(-1))===String(r),'copy',i)
 else T.push(r)
}
ok(re.lastIndex===66552&&bits.length===66552,'length')
let M=JSON.parse(read('Map.json')), labels=new Set(), normal=new Set(), stronger=new Set(), events=[], stops=0, walks=0, checks=0,skip=0
const phases=[
 ['count',/^count$/,6,'CHTUPV'],
 ['count',/^more$/,0,'CHTUPV'],
 ['file',/^pFind/,1,'HTUV'],
 ['file',/^clearCount/,6,'CHTUV'],
 ['file',/^pHome/,0,'HTUV'],
 ['input',/^(xHome|resetBoot)$/,0,'CHUJV'],['input',/^xBack$/,0,'CUJV'],
 ['input',/^(xNew|clearX|xFind.)$/,2,'CUJV'],
 ['input',/^(pair.|data.x)$/,3,'CHUJV'],
 ['read',/^(head|place..)$/,2,'U'],
 ['read',/^(back..|home..|seekResume)$/,0,'U'],
 ['read',/^(pc[01]|resume)$/,1,'U'],
 ['read',/^(select|skipRead|skipReadrun|write|dir.|event|out)$/,5,'CU'],
 ['move',/^put..$/,3,'HU'],
 ['move',/^origin..$/,0,'HU'],
 ['send',/^(rewind.|logHome.)$/,0,'C'],
 ['send',/^entry.$/,6,'C'],
 ['send',/^append.$/,7,'C'],
 ['jump',/^seekCursor$/,4,''],
 ['jump',/^unary$/,5,'U'],
 ['jump',/^pcSeek$/,1,''],
 ['jump',/^skip[01](run)?$/,5,'C']
]
let sides={}
function expect(k,bit,reason){
 ok(sides[k]===undefined,k)
 sides[k]=[Number(bit),reason]
}
let header=('1101'+'0'.repeat(9)+'0111').replace(/./g,x=>'1'+x)
for(let i=0;i<34;i++)expect(i?'init'+(i===1?'':i-1):'boot',header[i],'prefix')
for(let a of ['length','getProgram','getInput']){
 for(let i=+(a!=='length');i<18;i++)expect(a+(i||''),1-i%2,'tail')
 if(a!=='getInput')expect(a+'check',1,'packet')
 for(let i=0;i<6;i++)expect(a+'take'+(i||''),+(i>0),'packet')
}
for(let k of 'first storeP0 storeP1 incP xNew beginPC beginHead pair0 pair1 data0x data1x resume00 resume01 resume10 resume11 mark cursor2 cursor0 cursor1 initPC append0 append1 renew new'.split(' '))expect(k,0,'fresh')
for(let k of ['cycle','clearCount'])expect(k,1,'marked')
for(let k of ['blockH1','block01','block11'])expect(k,0,'control')
for(let k of ['send0','send1','return'])expect(k,0,'guard')
for(let l of read('Scan.txt').trim().split('\n')){
 let [k,...cols]=l.split(' ');ok(cols.length===2&&!labels.has(k)&&Number.isInteger(M[k]),k);labels.add(k)
 for(let b=0;b<2;b++){
 let e=cols[b],q=M[k]
 if(e==='-'){ok(sides[k]&&sides[k][0]===1-b,'dash',k,b);skip++;continue}
 if(e==='!'){ok(k==='end'&&T[2*q+b]===null);stops++;continue}
 let [w,d,t,z='']=e.split(',');d=Number(d);let sign=Math.sign(d);walks++
 for(let j=0;j<Math.abs(d);j++){
 let x=j?0:b,r=T[2*q+x]
 ok(!j||(q!==96&&q!==508),'alias',k)
 ok(r&&r[0]===(j?0:+w)&&r[1]===sign,'path',k,b,j)
 let masked=j>0&&z.includes(String(j%8||8))
 normal.add(2*q+x);stronger.add(2*q+x);checks++
 if(j){
 let s=T[2*q+1],both=!!(s&&s[0]===1&&s[1]===sign&&s[2]===r[2])
 if(both)stronger.add(2*q+1)
 if(!masked){ok(both,'unmasked',k,b,j);checks++;normal.add(2*q+1)}
 else {
 let [phase,,start,empty]=phases.find(x=>x[1].test(k))||[]
 ok(phase,'phase',k)
 let field='OCHTUPJV'[(start+sign*j+80)%8]
 ok(field==='O'?sign>0:empty.includes(field),'field',k,b,j,field)
 events.push([phase,k,b,j,q,field,both?1:0])
 }
 }
 q=r[2]
 }
 ok(M[t]===q,'exit',k,b)
 }
}
ok(labels.size===349&&Object.keys(M).length===349&&M.boot===0&&stops===2&&walks===558)
ok(skip===138&&Object.keys(sides).length===skip&&checks===1844&&normal.size===1479&&stronger.size===1489&&events.length===246&&events.filter(r=>r[6]).length===30)
const by={}
for(let [phase,k,b,j,q,field,extra] of events){let row=by[phase]??={};row[field]=(row[field]||0)+1}
console.log(JSON.stringify({walks,stops,skip,checks,normal:normal.size,expanded:stronger.size,masked:events.length,redundant:events.filter(t=>t[6]).length,by,sides,events}))
