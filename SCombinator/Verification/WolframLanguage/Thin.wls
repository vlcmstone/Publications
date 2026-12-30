(* Native replay with read barriers. Slots 1..seedEnd are immutable.
   At a complete collection only, some right children can be replaced
   by a summary containing the exact small-pattern class and parity.
   A summary is never a leaf, nor a concrete application to open.
   The 19th integer stores the protected seed prefix length. *)
homeDir=DirectoryName[$InputFileName];
Get[FileNameJoin[{homeDir,"Fixed50.wl"}]];
ensure[c_,msg_]:=If[!TrueQ[c],Print["S replay failed ",msg];Exit[1]];
ensure[Floor[$VersionNumber]==15,"engine"];
Print["ENGINE ",$Version," ",$SystemID];
Begin["Limited50`"];
classes=With[{m=Fixed50`Private`matrix},
 Table[2 m[[1+Quotient[u,2],1+Quotient[v,2]]]+Mod[u+v,2],
  {u,0,2 Length[m]-1},{v,0,2 Length[m]-1}]];
machine=Compile[{{initial,_Integer,1},{combine,_Integer,2},
 {reader,_Integer,3},{zero,_Integer},{one,_Integer},{tt,_Integer},{ww,_Integer},
 {limit,_Integer},{cap,_Integer},{batch,_Integer}},
 Module[{l=Table[1,{cap}],r=Table[1,{cap}],a=Table[0,{cap}],
   st=Table[1,{524288}],mark=Table[0,{cap}],weak=Table[0,{cap}],answer={0},payload={0},
   n=initial[[16]],base=initial[[16]],k=initial[[12]]-initial[[13]],retired=initial[[13]],
   i=initial[[2]],j=0,u=0,v=0,h=0,f=0,g=0,x=0,b=0,o=0,tag=0,
   first=-1,flat=-1,sealed=initial[[5]],flags=initial[[17]],q=initial[[9]],
   growth=initial[[10]],peak=initial[[11]],lo=initial[[14]],
   raw=initial[[6]],saved=initial[[18]],word=1,committed=0,cuts=initial[[15]],
   dest=0,stop=0,w=0,z=0,cand=0,d=0,event=initial[[8]],
   seedEnd=initial[[19]],ghost=cap-256,slots=Length[combine]},
  a[[1]]=3;
  For[j=0,j<slots,j++,a[[ghost+j]]=j];
  (* Reserve only non-leaf summaries. 2 and 3 would classify S. *)
  For[j=2,j<=n,j++,
   h=initial[[19+j]];u=Mod[h,16777216];v=Quotient[h,16777216];
   If[u<1||v<1||(u>=j&&(u<ghost||u>=ghost+slots))||
      (v>=j&&(v<ghost||v>=ghost+slots))||
      u==ghost+2||u==ghost+3||v==ghost+2||v==ghost+3||
      (j<=seedEnd&&(u>=ghost||v>=ghost)),stop=14;Break[]];
   l[[j]]=u;r[[j]]=v;a[[j]]=combine[[1+a[[u]],1+a[[v]]]]];
  For[j=1,j<=k,j++,
   u=initial[[19+n+j]];If[u<1||u==ghost+2||u==ghost+3||(u>n&&(u<ghost||u>=ghost+slots)),stop=15;Break[]];st[[j]]=u];
  While[stop==0,
   If[k<3,stop=1;Break[]];
   (* Stop at a boundary before reading its state. A successful answer
      instead gets the entire 128-step tail in this invocation. *)
   If[k+retired>peak,peak=k+retired];If[retired>0&&k<lo,lo=k];
   If[i==limit&&first<0,Break[]];
   f=st[[k]];g=st[[k-1]];x=st[[k-2]];
   If[Quotient[a[[f]],2]==zero,flags--];If[Quotient[a[[g]],2]==zero,flags--];
   If[flags>0,If[first<0,first=i],If[first>=0,stop=2;Break[]]];
   If[x==1,If[flat>=0,stop=3;Break[]];flat=i];
   (* Word order is from the oldest argument towards the head.
      A sentinel 1 preserves the empty word and final zeroes. *)
   If[first>=0,
    word=saved;
    For[j=1,j<=k,j++,
     u=st[[j]];If[u>=ghost,stop=21;Break[]];
      tag=Quotient[a[[l[[u]]]],2];
      If[tag==zero||tag==one,
       h=r[[u]];If[h>=ghost,stop=22;Break[]];
       h=r[[h]];If[h>=ghost,stop=23;Break[]];
       h=l[[h]];If[h>=ghost,stop=24;Break[]];
      If[l[[h]]==1&&r[[h]]!=1,
       If[word>=1152921504606846976,stop=4;Break[]];
       word=2 word+If[tag==one,1,0]]]];
    If[first==i,committed=word];
    If[first>=0&&committed!=word,stop=5;Break[]]];
   If[(first>=0&&i==first+128)||stop!=0,Break[]];
   (* One contraction. The only letter supplied to the reader is b. *)
   b=1-Mod[a[[x]],2];growth=Mod[65537 growth+b,2147483647];
   o=reader[[q,b+1,1]];q=reader[[q,b+1,2]];
   If[o>0,
    If[sealed>=0,stop=6;Break[]];
    If[o==3,sealed=i+1,
     If[raw>=1152921504606846976,stop=7;Break[]];
     event=i+1;raw=2 raw+o-1]];
   If[n+1>=ghost,stop=8;Break[]];
   n++;l[[n]]=g;r[[n]]=x;a[[n]]=combine[[1+a[[g]],1+a[[x]]]];
   st[[k-2]]=n;st[[k-1]]=x;k--;
   If[Quotient[a[[n]],2]==zero,flags++];
   While[f>1,
    If[f>=ghost,stop=25;Break[]];
    If[k==524288,stop=9;Break[]];
    k++;u=r[[f]];st[[k]]=u;
    If[Quotient[a[[u]],2]==zero,flags++];f=l[[f]]];
   i++;
   If[n-base==131072,
    If[k>128,
     For[j=1,j<=k-128,j++,
      u=st[[j]];If[u>=ghost,stop=21;Break[]];
      tag=Quotient[a[[l[[u]]]],2];
      If[tag==zero||tag==one,
       h=r[[u]];If[h>=ghost,stop=22;Break[]];
       h=r[[h]];If[h>=ghost,stop=23;Break[]];
       h=l[[h]];If[h>=ghost,stop=24;Break[]];
       If[l[[h]]==1&&r[[h]]!=1,
        If[saved>=1152921504606846976,stop=10;Break[]];
        saved=2 saved+If[tag==one,1,0]]]];
     retired+=k-128;
     For[j=1,j<=128,j++,st[[j]]=st[[k-128+j]]];k=128];
    If[stop!=0,Break[]];
    (* Each block is copied in increasing index order. A full
       collection inspects only concrete neighbours as hints. *)
    (* A full collection on the first crossing is sufficient. When a
       full collection itself retained over six million nodes, sweep only
       the young suffix until the next regular or emergency full pass. *)
    If[i==limit||i==1048576||Mod[i,8388608]==0||
       (n>6000000&&(batch==0||base<=6000000||n+131072>=8000000)),base=seedEnd];
    For[j=1,j<=n-base,j++,mark[[j]]=0;weak[[j]]=0];
    For[j=1,j<=k,j++,u=st[[j]];If[u>base&&u<ghost,mark[[u-base]]=1]];
    For[j=n,j>base,j--,
     If[mark[[j-base]]==1,
      u=l[[j]];v=r[[j]];
      If[base==seedEnd&&u>base&&u<ghost&&v>base&&v<ghost&&l[[u]]==1,
       w=r[[u]];cand=0;
       If[w>base&&w<ghost&&Quotient[a[[l[[w]]]],2]==tt,
        If[Quotient[a[[l[[v]]]],2]==tt,cand=v,
         z=r[[v]];
         If[z>base&&z<ghost&&l[[z]]==1,
          d=r[[z]];
          If[d>base&&d<ghost&&Quotient[a[[l[[d]]]],2]==ww,cand=d]]]];
       If[cand>base,If[r[[cand]]>base&&r[[cand]]<ghost,
        weak[[cand-base]]=ghost+a[[r[[cand]]]]]]];
      If[u>base&&u<ghost,mark[[u-base]]=1];
      If[weak[[j-base]]==0&&v>base&&v<ghost,mark[[v-base]]=1]]];
    dest=base;
    For[j=base+1,j<=n,j++,
     If[mark[[j-base]]==1,
      u=l[[j]];v=r[[j]];
      If[weak[[j-base]]>=ghost,
       If[v<=base||v>=ghost,stop=26;Break[]];
       v=weak[[j-base]]];
      If[u>base&&u<ghost,u=mark[[u-base]];If[u<=base,stop=11;Break[]]];
      If[v>base&&v<ghost,v=mark[[v-base]];If[v<=base,stop=12;Break[]]];
      dest++;
      If[a[[j]]!=combine[[1+a[[u]],1+a[[v]]]],stop=27;Break[]];
      l[[dest]]=u;r[[dest]]=v;a[[dest]]=a[[j]];mark[[j-base]]=dest]];
    If[stop!=0,Break[]];
    For[j=1,j<=k,j++,u=st[[j]];
     If[u>base&&u<ghost,st[[j]]=mark[[u-base]];If[st[[j]]<=base,stop=13;Break[]]]];
    n=dest;base=dest;cuts++]];
  answer={stop,i,first,flat,sealed,raw,word,event,q,growth,peak,k+retired,
          retired,lo,cuts,n,flags,saved,seedEnd};
  payload=Table[0,{If[stop==0&&first<0,n+k,0]}];
  If[stop==0&&first<0,
   For[j=1,j<=n,j++,payload[[j]]=l[[j]]+16777216 r[[j]]];
   For[j=1,j<=k,j++,payload[[n+j]]=st[[j]]]];
  Join[answer,payload]],
 CompilationTarget->"WVM",Parallelization->False];

initial[seed_]:=Module[{z=StartS[seed],v,heap},
 v=z["Stack"];heap=z["Edges"];
 Join[{0,0,-1,-1,-1,1,1,-1,1,0,0,Length[v],0,128,0,Length[heap],
       Count[z["Code"][[v]],Fixed50`Private`code0],1,Length[heap]},
      heap[[All,1]]+16777216 heap[[All,2]],v]];
valid[t_,offset_]:= (VectorQ[t,IntegerQ]&&Length[t]>=23&&t[[1;;4]]==={0,offset,-1,-1}
 &&(t[[5]]==-1||t[[5]]==offset)&&1<=t[[9]]<=106&&0<=t[[10]]<2147483647
 &&0<=t[[13]]<t[[12]]&&3<=t[[12]]-t[[13]]<=128&&1<=t[[16]]<=8000000
 &&0<=t[[17]]<=t[[12]]&&t[[18]]>=1&&1<t[[19]]<=t[[16]]&&t[[20]]==16777217
 &&Length[t]==19+t[[16]]+t[[12]]-t[[13]]&&t[[15]] 131072==offset);
tt=Fixed50`Private`identity[{0,0}];
ww=Fixed50`Private`identity[{0,{0,{0,0}}}];
Global`ensure[0<tt&&tt!=ww&&ww>0&&Length[classes]<256,"small classes"];
exec[s_,target_,batch_:1]:=machine[s,classes,SmallTableS,Fixed50`Private`code0,
    Fixed50`Private`code1,tt,ww,target,12000000,batch];

Global`ensure[Head[machine]===CompiledFunction,"machine"];
req=Import["vm.json","RawJSON"];
sample=req["name"];offset=req["offset"];limit=offset+1048576 req["span"];
(* Only four continuations from authenticated 16 Mi-step prefixes.
   The machine, the per-call limit and the checkpoint layout are unchanged. *)
ceiling=If[offset>=16777216&&$SystemWordLength===64,
 Switch[sample,"110"|"111",8500000000,"not0",4000000000,"not1",5000000000,_,700000000],
 700000000];
Global`ensure[IntegerQ[offset]&&IntegerQ[limit]&&0<=offset<limit<=ceiling&&
 MemberQ[{1,4,8,16,32,64},req["span"]],"request"];
If[offset==0,
 seed=Switch[sample,"empty",CompileFixed[TwinTable[{{Null,Null}}],{}],
   "id",CompileFixed[TwinTable[{{Null,Null}}],{1,0}],
   "right",CompileFixed[TwinTable[{{{0,1,1},Null}}],{0,1,1}],
   "110",CompileFixed[TwinTable[{{Null,{1,0,0}},{{1,0,1},Null}}],{1,1,0}],
   "111",CompileFixed[TwinTable[{{Null,{1,0,0}},{{1,0,1},Null}}],{1,1,1}],
   "not0",CompileFixed[TwinTable[{{{1,1,1},Null},{{0,1,0},{0,0,0}}}],{0,0}],
   "not1",CompileFixed[TwinTable[{{{1,1,1},Null},{{0,1,0},{0,0,0}}}],{0,1}],_,$Failed];
 Global`ensure[AssociationQ[seed],"seed"];
 profile=Join[ShapeS[seed],seed["Hash"]];start=initial[seed],
 profile={};path=req["path"];
 Global`ensure[FileByteCount[path]==req["bytes"]&&FileHash[path,"SHA256","HexString"]==req["digest"],"object"];
 start=BinaryReadList[path,"Integer64",ByteOrdering->-1]];
Global`ensure[valid[start,offset],"initial record"];
If[TrueQ[req["test"]],
 (* Same full state including all retained applications, no interpolation. *)
 Global`ensure[limit==4194304&&offset==0,"test size"];
 cut=exec[start,1048576];Global`ensure[valid[cut,1048576],"cut"];
 split=exec[cut,limit]];
alternate={};
If[TrueQ[Lookup[req,"cross",False]],
 Global`ensure[sample=="110"&&offset==6101663744&&req["span"]==1,"cross scope"];
 control=exec[start,limit,0];
 Global`ensure[valid[control,limit],"control frontier"];
 alternate=Take[control,19];Clear[control]];
result=exec[start,limit];
If[ListQ[result]&&Length[result]>=19&&result[[1]]!=0,Print["BARRIER ",Take[result,19]]];
Global`ensure[VectorQ[result,IntegerQ]&&Length[result]>=19&&result[[1]]==0,"calculation"];
If[TrueQ[req["test"]],Global`ensure[result===split,"different restart"]];
desc=Take[result,19];digest="";
If[Length[alternate]>0,
 Global`ensure[Delete[desc,16]===Delete[alternate,16],"calendar agreement"]];
If[desc[[3]]<0,
 Global`ensure[valid[result,limit]&&Length[result]<=8000147,"outgoing record"];
 dest=OpenWrite["new.bin",BinaryFormat->True];BinaryWrite[dest,result,"Integer64",ByteOrdering->-1];Close[dest];
 Global`ensure[FileByteCount["new.bin"]==8 Length[result]&&
   BinaryReadList["new.bin","Integer64",ByteOrdering->-1]===result,"write/read"];
 digest=FileHash["new.bin","SHA256","HexString"],
 Global`ensure[Length[result]==19&&desc[[2]]==desc[[3]]+128&&
 desc[[3]]==desc[[4]]==desc[[5]]&&desc[[6]]==desc[[7]],"answer"]];
Export["vmreply.json",<|"profile"->profile,"state"->desc,"alternate"->alternate,"sha256"->digest|>,"RawJSON"];
Print["S replay interval OK"];
End[];
