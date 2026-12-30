"use strict"
const model=require("../../Checks/Builder.js")
const original=JSON.parse(require("fs").readFileSync(require("path").join(__dirname,"../../WolframLanguage/Fixed50.wl"),"utf8").match(/^rows=(.*);$/m)[1].replaceAll("{","[").replaceAll("}","]").replaceAll("Null","null"))
const make=r=>({...model,...model.constructors({order:r.map(x=>x[0]),rows:r.map(x=>x.slice(1))})})
const ok=b=>{if(!b)throw Error("projection")}
module.exports={original,make,ok}
