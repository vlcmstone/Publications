"use strict"
const fs=require("fs"),get=p=>fs.readFileSync(p,"utf8"),model=require("./Builder.js")
const rows=JSON.parse(get("WolframLanguage/Fixed50.wl").match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const {L,R,calls,program,channel,p,seed}=model.constructors({order:rows.map(r=>r[0]),rows:rows.map(r=>r.slice(1))})
const check=b=>{if(!b)throw Error('mismatch')}
function walk(x,path){for(let c of path)x=(c==='L'?L:R)[x];return x}
const P='LRRRRRRLRR'.repeat(50)+'L',J=walk(p,P)
const spine=x=>{let a=[];while(x>1){a.push(R[x]);x=L[x]}return a.reverse()}
check(spine(J).length>=3)
for(let w of [[],[0],[1],[1,1,0]]){
 let a=seed(w),D='R'+'RRR'.repeat(375+10*w.length)+'RRLRR'+P
 check(walk(a,'R'+D)===J&&walk(a,'LLRRRR'+P)===J)
 let red=[]
 let todo=[[a,'']];while(todo.length){let [x,path]=todo.pop();if(x===J){red.push(path);continue}if(x===1)continue;if(spine(x).length===3)red.push(path);todo.push([L[x],path+'L'],[R[x],path+'R'])}
 console.log(w.length,J,red.map(x=>x.length));check(red.length===3)
}