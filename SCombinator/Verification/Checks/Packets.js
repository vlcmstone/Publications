"use strict"
const table=` 0  long probe
64  load    R1  restore  .-...
66  load    R3  load     0(--)...
67  load    R0  load     1(--)...
51  restore Y1  restore  -...0
52  restore Y2  restore  -...1
11  dec     Q1  dec      0..-.
12  dec     Q2  clear    ...-.
13  clear   X0  undo     ...0.
14  undo    Y1  undo     -..1.
15  undo    Y0  skip     .....
20  skip    X1  sb       0...-
21  skip    X0  dec      1...-
28  sb      X1  skip     0...-
29  sb      X0  skip     1...-
10  dec     Q0  flush    .....
17  flush   Y1  flush    -....
18  flush   Y0  choose   .....
 6  scan    R1  fork     ...0.
 7  scan    X0  fork     ...1.
 8  fork    X0  dec      ...0. or ...1.
30  choose  X1  write    0...-
31  choose  X0  more     1...-
32  drop0   R2  dir0     0-..-
62  drop1   R2  dir1     0-..-
33  drop0   R0  dir0     0...-
63  drop1   R0  dir1     0...-
35  write   X1  drop0    0...-
36  write   X0  drop1    1...-
37  dir0    X1  prev     00..-
38  dir0    X0  pairs    1.0.-
39  dir1    X1  prev     01..-
40  dir1    X0  pairs    1.1.-
43  prev    L1  pairs    .0-..
44  prev    L2  pairs    .1-..
42  prev    L0  pairs    .0...
45  pairs   X1  bit      0...-
46  pairs   X0  restore  1...-
47  bit     X1  pairs    0..0-
48  bit     X0  pairs    1..1-
50  restore Y0  scan     .....
53  more    R1  stop     .....
54  more    X0  emit     .-...
55  emit    R2  present  .....
56  short probe
57  emit    R0  stop     .....  0
58  present R1  more     .-...  0
59  short probe
60  present X0  more     .-...  1
61  short probe`.trim().split('\n').map(l=>l.trim().replace(' or ...1.','').replace('(--)', 'x').split(/\s+/))
const edges=table.filter(t=>t.length>=5).flatMap(t=>t[0]==8?[t,[...t.slice(0,4),'...1.']]:[t])
const repeat=(x,n)=>Array(n).fill(x),a=n=>repeat("A",n),b=n=>repeat("B",n),op=(k,...v)=>v.length?[k,v]:k
function mass(k,n){return n?[op(k,...mass(k,(n-1)>>1)),...n%2?[]:[k]]:[]}
const off=(p,j)=>j?off(p,j-1)+(edges.some(t=>t[3]==p&&/[01]/.test(t[4][j-1]))?7:2):0
const digit=i=>i?[op("A",op("B","G","B")),...a(4),op("A",op("B",op("B","B")),"G",op("A","A")),...a(4)]:[op("B",op("B","B"),"G","A"),...a(3),op("A",op("A",op("B","B")),"G","A"),...a(5)]
function expand(l){function wt(t){if(t=="B")return 1;check(t[0]=="B");return 1+2*t[1].reduce((z,x)=>z+wt(x),0)}let i=l.indexOf("G");return [...b(l.slice(0,i).reduce((z,x)=>z+(wt(x)+1)/2,0)),...l.slice(i)]}
const eq=(x,y)=>JSON.stringify(x)==JSON.stringify(y)
function check(x,...args){if(!x)throw Error(JSON.stringify(args).slice(0,400))}
let max=0,probes=0
let runs=0,steps=0,maxG=0,weights=0,access=0,wr=0,maxRunG=0,mode="layer",worst={},origins=0
function run(k,l,r,end){
 let U=0,n=0,pay=0,g=0,peak=0
 function init(v){return [...v,null].reverse().map(x=>{
   let w=[0,1,147,99991][origins++%4];U+=w;return {x,w,hits:0}
 })}
 let L=init(l),R=init(r)
 while(!end(k,{length:L.length-1},{length:R.length-1})){
   check(n<3000000)
   if(Array.isArray(k)){
    let [h,v]=k;for(let x of [...v].reverse()){L.push({x,w:0});R.push({x,w:0,hits:0});n++} k=h
   }else{
    n++
    let c=k=="A"?L.at(-1):R.at(-1)
    check(c.x!==null);pay+=c.w
    if(k=="A"){L.pop();L.at(-1).w+=11;R.at(-1).w+=11}
    else if(k=="B"){R.pop();L.at(-1).w+=9;R.at(-1).w+=18}
    else{check(k=="G");L.at(-1).w+=8;R.at(-1).w+=15;g++;peak=Math.max(peak,++c.hits)}
    k=c.x
   }
 }
 let rest=[...L,...R].reduce((z,x)=>z+x.w,0)
 check(rest<=U+36*n&&pay<=(peak+1)*(U+36*n))
 if(k=="B"||k=="G")check(R.length===1)
 
 maxRunG=Math.max(maxRunG,g);maxG=Math.max(maxG,peak);runs++;steps+=n;weights+=pay;max=Math.max(max,n)
 let m=worst[mode]??={runs:0,peak:0,ops:0,retained:0};m.runs++;m.peak=Math.max(m.peak,peak);m.ops=Math.max(m.ops,n);m.retained+=R.filter(x=>x.hits>0).length
 return [k,L.slice(1).reverse().map(c=>c.x),R.slice(1).reverse().map(c=>c.x),n]
}

let h=op("A","A",op("A","A","A"),...digit(0))
let neg=(k,l,r)=>k=="A"&&!l.length&&!r.length
let guard=run("G",["B","G","B"],a(2),neg)[3]
access=run("G",["B",h,...b(6)],a(1),neg)[3]
let [_,ll,rr,n]=run("A",["B",h],["A"],(k,l,r)=>k=="A"&&!l.length&&r.length==11)
check(guard===7&&eq(rr,["A",...digit(0)]))
let test=run("G",["B","B"],a(1),(k,l,r)=>!r.length&&k=="B")
let u=off("load",5),v=off("load",1)
let g=op("B",...mass("B",71),"G","B",h)
let [kk,left,right,first]=run(g,[],[],(k,l,r)=>k=="B"&&!r.length&&l.length>2)
check(eq(expand([kk,...left]),[...b(65),"G","B",h]))
let tr=[["G",["B","G","B"],a(2)]]
for(let i=0;i<7;i++){let [k,l,r]=tr.at(-1);tr.push(k=="A"?[l[0],l.slice(1),r]:[r[0],l,k=="G"?r:r.slice(1)])}
check(eq(tr.at(-1),["A",[],[]]))
check(access==150&&n==86&&u==15&&v==7)
let old=[...digit(1)],prefix=["A",...old]
let end=(k,l,r)=>k=="A"&&!l.length&&r.length==21
let w=run("A",["B",h],prefix,end)
check(eq(w[2],["A",...digit(0),...old]))
let pop=run("A",[...b(6),op("A","A")],w[2],(k,l,r)=>k=="A"&&!l.length&&r.length==11)
check(eq(pop[2],prefix))
const fs=require("node:fs"),path=require("node:path")
let manuscript=fs.readFileSync(path.join(__dirname,"..","Manuscript.tex"),"utf8")
const parsed=manuscript.split("Tag Phase")[1].split("\n").slice(1).join("\n").split("\\end{Verbatim}")[0].trim().split("\n").filter(l=>l.trim()).map(l=>l.trim().replace(" or ...1.","").replace("(--)","x").split(/\s+/))
check(parsed.length===50&&eq(parsed,table))
console.log(JSON.stringify({tr,guard,access,first,n,pop:pop[3],u,v}))
