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
const check=b=>{if(!b)throw Error("mismatch")}
function encode(M){return M.flatMap(e=>Array(2).fill(e?("0"+e[0]+"0"+e[1]+(e[2]?e[2].toString(2).replace(/./g,x=>"0"+x):"")+"1"):"1")).join("")}
function logic(M,z){
 let p=encode(M),st=["",p.replace(/./g,x=>"1"+x)+"0"+z,"","",""],pc="load",out="",tags=[],k=0
 while(pc!="stop"){
   if(pc=="scan"&&k++==20)return {status:"prefix"}
   let [tag,ph,test,next,edit,note]=table.find(([,q,t])=>{
     if(pc!=q)return false
     let l=st["YRLQX".indexOf(t[0])]
     return [true,l?l[0]=="0":"RX".includes(t[0]),!!l,l[1]=="0"][+t[1]]
   })
   st=st.map((v,i)=>edit[i]=="."?v:edit[i]=="-"?v.slice(1):edit[i]=="x"?v.slice(2):edit[i]+v)
   pc=next;out+=note||"";tags.push(+tag);check(tags.length<20000)
 }
 return {status:"halt",out,s:tags.length,k:k-1,P:p.length,tags}
}
function direct(M,z){
 let q=0,i=0,t=new Map([...z].map((x,i)=>[i,+x]))
 for(let j=0;j<20;j++){
 let e=M[2*q+(t.get(i)||0)]
 if(!e){let out="";while(t.get(i)){out+=(t.get(i+1)||0);i+=2}return {status:"halt",out,k:j}}
 t.set(i,e[0]);i+=e[1]?1:-1;q=e[2]
 }
 return {status:"prefix"}
}
const acts=[null,[0,0,0],[0,1,0],[1,0,0],[1,1,0]]
let counts={halt:0,prefix:0}
for(let a of acts)for(let b of acts)for(let i=1;i<64;i++){
 let z=i.toString(2).slice(1),u=logic([a,b],z),v=direct([a,b],z)
 check(u.status==v.status&&u.out==v.out&&u.k==v.k);counts[u.status]++
}
let M=[null,[0,0,1],[0,1,1],null]
let rows=["110","111","100"].map(z=>{let u=logic(M,z),v=direct(M,z)
 check(u.status==v.status&&u.out==v.out&&u.k==v.k)
 return {z,...u}})
console.log(JSON.stringify({counts,rows}))
