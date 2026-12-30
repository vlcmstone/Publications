"use strict"
// Standalone original vector plate. Integer coordinates in a top-down grid.
// Glyphs are paths so no system fonts or third-party assets are required.
const W=900,H=260,ink="142b3b",teal="00685d",mute="516575",pale="e5f1ee",gray="c4d2d2",white="ffffff"
let ops=[]
function line(p,c=ink,w=2){ops.push({p,c,w})}
function box(x,y,a,b,c){ops.push({p:[[x,y],[x+a,y],[x+a,y+b],[x,y+b]],c,w:0})}
const font={
 A:"0815305568 1666",B:"080040615263445404 4465684808",C:"6120100107184867",
 D:"080030516267483808",E:"60000868 0454",F:"600008 0454",G:"61201001071848676434",H:"0008 6068 0464",I:"103050 3038 1858",J:"6067381806",K:"0008 6005 2468",L:"000868",
 M:"0800346068",N:"08006860",O:"10205061675818070110",P:"08005061635404",Q:"105061675818070110 4568",R:"08005061635404 3468",S:"615010010314546567581807",T:"0060 3038",U:"000718486760",V:"003860",W:"0018345860",X:"0068 0860",Y:"003460 3438",Z:"00600868",
 "0":"205061675818070120 1761","1":"123038 1858","[":"40202848","]":"20404828",",":"363728","=":"0363 0565","?":"0110506163543435 3738"
}
font.A="083068 1555";font.B="08005061635404 5465675808"
function label(t,x,y,size,c=ink,w=1.95){
 let s=size/8;x-=((t.length-1)*8.5+6)*s/2
 for(let k of t){if(k!=" ")for(let str of font[k].split(" "))line(str.match(/../g).map(z=>[x+s*(+z[0]),y+s*(+z[1])]),c,w);x+=8.5*s}
}
function arr(x,y,t,c){
 let d=Math.sign(t-y);line([[x,y],[x,t]],c,2.4);line([[x-5,t-d*7],[x,t],[x+5,t-d*7]],c,2.4)
}
box(0,0,W,H,white)
for(let i=0;i<3;i++){
 let x=150+i*300,y=203-61*i
 if(i)line([[x-150,11],[x-150,H-11]],gray,1.3)
 label(["A   INITIAL","B   PUSH 0","C   POP"][i],x,12,16,ink,2.45)
 label("TOP?",x-91,48,13,mute)
 for(let j=0;j<=i;j++){
   let t=203-61*j
   box(x-97,t,194,44,j==i?pale:"f3f6f7")
   box(x-97,t,4,44,j==i?teal:gray)
   label(["BASE","PUSH 0","POP"][j],x-45,t+15,13,ink)
   label(["[1]","[0,1]","[1]"][j],x+46,t+14,15,j==i?teal:mute,2.1)
 }
 line([[x-120,69],[x-120,225],[x-104,225]],mute)
 for(let j=0;j<=i;j++){let t=225-j*61;line([[x-120,t],[x-104,t]],mute);line([[x+104,t],[x+120,t]],teal)}
 arr(x-120,69,219,mute);arr(x+120,225,68,teal)
 label(["TOP = 1","TOP = 0","TOP = 1"][i],x+72,45,15,teal,2.3)
}
const str=x=>String(+x.toFixed(3)),xy=p=>p.map(str).join(" ")
let svg='<svg xmlns="http://www.w3.org/2000/svg" width="900" height="260" viewBox="0 0 900 260"><title>Memory without erasure. Read down the layers and apply the edits upwards.</title>\n',stream="1 J 1 j\n"
for(let {p,c,w} of ops){
 let color=c.match(/../g).map(z=>str(parseInt(z,16)/255)).join(" ")
 svg+='<path d="M'+p.map(xy).join(' L')+(w?'" stroke="#'+c+'" stroke-linecap="round" stroke-linejoin="round" stroke-width="'+w+'" fill="none"':'Z" fill="#'+c+'"')+'/>\n'
 stream+=color+(w?' RG '+w+' w ':' rg ')+p.map(([x,y],i)=>xy([x,H-y])+(i?' l':' m')).join(' ')+(w?' S\n':' h f\n')
}
svg+="</svg>\n"
let pdf="%PDF-1.4\n",idx=[]
for(let o of ["<< /Type /Catalog /Pages 2 0 R >>","<< /Type /Pages /Count 1 /Kids [3 0 R] >>","<< /Type /Page /Parent 2 0 R /MediaBox [0 0 "+W+" "+H+"] /Resources << >> /Contents 4 0 R >>","<< /Length "+stream.length+" >>\nstream\n"+stream+"endstream"]){
 idx.push(pdf.length);pdf+=idx.length+" 0 obj\n"+o+"\nendobj\n"
}
let start=pdf.length
pdf+="xref\n0 5\n0000000000 65535 f \n"+idx.map(n=>String(n).padStart(10,"0")+" 00000 n \n").join("")+"trailer\n<< /Size 5 /Root 1 0 R >>\nstartxref\n"+start+"\n%%EOF\n"
function raster(){
 const a=new Uint32Array(4*W*H)
 for(let {p,c,w} of ops){
 let col=parseInt(c,16)
 if(!w){for(let y=p[0][1]*2;y<p[2][1]*2;y++)a.fill(col,y*W*2+p[0][0]*2,y*W*2+p[2][0]*2);continue}
 for(let i=1;i<p.length;i++){
 let [x,y]=p[i-1],[u,v]=p[i],d=u-x,e=v-y
 for(let j=Math.floor(2*Math.min(y,v)-w);j<=2*Math.max(y,v)+w;j++)for(let k=Math.floor(2*Math.min(x,u)-w);k<=2*Math.max(x,u)+w;k++){
 let X=(k+.5)/2-x,Y=(j+.5)/2-y,t=Math.min(1,Math.max(0,(X*d+Y*e)/(d*d+e*e||1)))
 if((X-t*d)**2+(Y-t*e)**2<=w*w/4)a[2*W*j+k]=col
 }
 }}
 let pal=[],map=new Map,raw=[]
 for(let j=0;j<H;j++){raw.push(0);for(let i=0;i<W;i++){
 let z=2*i+4*j*W,c=0;for(let b of [16,8,0])c=c*256+Math.round([0,1,2*W,2*W+1].reduce((s,k)=>s+(a[z+k]>>b&255),0)/4)
 if(!map.has(c)){map.set(c,map.size);pal.push(c>>16,c>>8&255,c&255)}
 raw.push(map.get(c))
 }}
 function be(n){return [n>>>24,n>>>16&255,n>>>8&255,n&255]}
 function chunk(type,data){let v=[...type].map(x=>x.charCodeAt(0)).concat(data),c=-1;for(let n of v){c^=n;for(let j=0;j<8;j++)c=c&1?(c>>>1)^0xedb88320:c>>>1}return [...be(data.length),...v,...be(~c)]}
 let A=1,B=0,z=[120,1],bits=0,b=0
 function put(v,n){b|=v<<bits;bits+=n;while(bits>=8){z.push(b&255);b>>>=8;bits-=8}}
 function code(k){let n=k<144?8:k<256?9:k<280?7:8,v=k<144?k+48:k<256?k+256:k<280?k-256:k-88;while(n--)put(v>>n&1,1)}
 put(3,3)
 for(let v of raw){A=(A+v)%65521;B=(B+A)%65521}
 for(let j=0;j<raw.length;){let k=j++;code(raw[k]);while(raw[j]==raw[k]&&j-k<=258)j++
 let l=j-k-1
 if(l<3){while(l-->0)code(raw[k]);continue}
 let i=0;while(i<28){let e=Math.max(0,(i>>2)-1),base=i<8?3+i:3+((4+i%4)<<e);if(l<base+(1<<e)&&l<258){code(i+257);put(l-base,e);break}i++}if(i==28)code(285);put(0,5)
 }
 code(256);if(bits)put(0,8-bits)
 z.push(...be(B*65536+A))
 return [137,80,78,71,13,10,26,10,...chunk("IHDR",[...be(W),...be(H),8,3,0,0,0]),...chunk("PLTE",pal),...chunk("IDAT",z),...chunk("IEND",[])]
}
const png=raster()
const fs=require("node:fs"),path=require("node:path")
for(const [ext,data] of [["pdf",pdf],["png",Buffer.from(png)],["svg",svg]])fs.writeFileSync(path.join(__dirname,"Memory."+ext),data)
