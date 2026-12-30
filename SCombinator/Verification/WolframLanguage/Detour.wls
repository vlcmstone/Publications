(* An adversarial schedule. Only the occurrence addresses after the
   30 head steps are hints. Check each whole address on the current
   term, rebuild every ancestor and read the measured delta directly. *)
homeDir=DirectoryName[$InputFileName];
Get[FileNameJoin[{homeDir,"Fixed50.wl"}]];
ensure[c_,msg_]:=If[!TrueQ[c],Print["S replay failed ",msg];Exit[1]];
ensure[Floor[$VersionNumber]===15,"engine"];
Print["ENGINE ",$Version," ",$SystemID];
witnesses=Import[FileNameJoin[{homeDir,"..","Evidence","Reserve.json"}],"RawJSON"];
plan=witnesses["plan"];
ensure[Length[plan["order"]]===49&&AllTrue[plan["order"],StringQ],"paths"];
step9[0,j_]:=Switch[j,0,1,2,3,4,5,_,6];
step9[8,_]=8;step9[1,0]=2;step9[3,0]=4;
step9[i_,j_]:=If[j==5&&MemberQ[{2,4,7},i],8,7];
bitsOf[w_]:=ToCharacterCode[w]-48;
trial[name_,table_,data_]:=Module[
 {seed=CompileFixed[table,data],want,code,order,dirs,stem,suffix,root,n,limit,
  edges,det,mass,level,h1,h2,tag,add,move,j,l,r,f,g,x,q=1,o,
  bits={},deltas={},signals={},clock=0,mon=LetterS[],raw=StageS[],kind,
  depth,guard,lowest=Infinity,after,tail,probe,view},
 want=SelectFirst[witnesses["tests"],#["name"]===name&];
 code=Join[FrameS[seed["ROM"]],{0},data];
 ensure[code===bitsOf[want["tape"]]&&seed["Hash"]===want["init"]["hash"],name<>" seed"];
 stem="LRRRRRRLRR";
 suffix={"Y"~~EndOfString->StringRepeat[stem,49]<>"LLL",
   "Z"~~EndOfString->StringRepeat["RRR",375+10 Length[code]]<>"RRLRR"<>StringRepeat[stem,50]<>"LLL"};
 order=StringReplace[plan["order"],suffix];
 ensure[Max[StringLength/@order]<=4096&&AllTrue[order,StringMatchQ[#,RegularExpression["[LR]+"]]&&StringContainsQ[#,"R"]&],"path bound"];
 Do[ensure[!StringStartsQ[order[[i]],order[[j]]],"disjoint positions"],{i,49},{j,DeleteCases[Range[49],i]}];
 dirs=(ToCharacterCode[#]/.{76->1,82->2})&/@order;
 root=seed["Root"];n=Length[seed["Edges"]];
 limit=n+30*19+49*3+Total[Length/@dirs];
 edges=Join[seed["Edges"],ConstantArray[{1,1},limit-n]];
 det=ConstantArray[0,limit];mass=ConstantArray[1,limit];level=ConstantArray[0,limit];
 h1=ConstantArray[7,limit];h2=ConstantArray[11,limit];
 tag[k_,a_,b_]:=(det[[k]]=step9[det[[a]],det[[b]]];
  mass[[k]]=mass[[a]]+mass[[b]];level[[k]]=Max[level[[a]],level[[b]]]+1;
  h1[[k]]=Mod[1009 h1[[a]]+104729 h1[[b]]+43,2147483647];
  h2[[k]]=Mod[8191 h2[[a]]+524287 h2[[b]]+193,2147483629]);
 Do[{l,r}=edges[[j]];ensure[1<=l<j&&1<=r<j,"ordered edges"];tag[j,l,r],{j,2,n}];
 view[]:={mass[[root]],2 mass[[root]]-1,level[[root]],{h1[[root]],h2[[root]]}};
 ensure[view[]===Lookup[want["init"],{"leaves","nodes","height","hash"}]&&!Accept9[seed],"initial"];
 add[a_,b_]:=(n++;ensure[n<=limit&&1<=a<n&&1<=b<n,"append"];
   edges[[n]]={a,b};tag[n,a,b];n);
 guard[]:=Module[{u=root,stack={}},
   While[u!=1,AppendTo[stack,edges[[u,2]]];u=edges[[u,1]]];
   ensure[Length[stack]>=3&&stack[[-3]]!=1&&det[[root]]!=8,"structural rejection"];
   lowest=Min[lowest,mass[[stack[[-3]]]]];Length[stack]-3];
 move[path_]:=Module[{u=root,t,lst=ConstantArray[0,Length[path]],z,a,b,duplicated,delta,bit},
   Do[ensure[u>1,"address"];lst[[i]]=u;u=edges[[u,path[[i]]]],{i,Length[path]}];
   ensure[u>1,"application"];{a,x}=edges[[u]];ensure[a>1,"two arguments"];
   {b,g}=edges[[a]];ensure[b>1&&edges[[b,1]]==1,"S redex"];f=edges[[b,2]];
   duplicated=mass[[x]];z=add[add[f,x],add[g,x]];
   Do[t=lst[[i]];z=If[path[[i]]==1,add[z,edges[[t,2]]],add[edges[[t,1]],z]],{i,Length[path],1,-1}];
   delta=mass[[z]]-mass[[root]];ensure[delta===duplicated-1,"unfolded growth"];root=z;
   bit=Mod[delta,2];AppendTo[deltas,delta];AppendTo[bits,bit];
   {o,q}=SmallTableS[[q,bit+1]];raw=StageS[raw,bit];{mon,kind}=LetterS[mon,bit];
   ensure[kind===o,"literal event"];clock++;If[o!=0,AppendTo[signals,{clock,o}]]];
 depth=guard[];
 Do[ensure[depth<=16,"head address"];move[ConstantArray[1,depth]];depth=guard[],{30}];
 probe=AdvanceS[StartS[seed],30];
 ensure[probe["Leaves"]===mass[[root]]&&probe["Small"]===q&&probe["FirstOn"]<0&&probe["FirstFlat"]<0,"head prefix"];
 Do[move[p];guard[],{p,dirs}];
 ensure[bits===bitsOf[plan["pre"]<>plan["pay"]]&&deltas===want["deltas"],"all 79 increments"];
 ensure[signals==={{79,3}}&&raw==={104,{},True}&&q==104&&lowest===want["min"]&&
   ParityResult[bits]==={}&&CompleteParityResult[bits]==={},"early false alarm"];
 ensure[view[]===Lookup[want["final"],{"leaves","nodes","height","hash"}],"final"];
 after=<|"Edges"->Take[edges,n],"Root"->root|>;
 ensure[!Accept9[after]&&ShapeS[after]==={2 mass[[root]]-1,mass[[root]],level[[root]]},"direct classifiers"];
 tail=AdvanceS[StartS[after],128];
 ensure[AssociationQ[tail]&&tail["Index"]===128&&tail["FirstOn"]<0&&tail["FirstFlat"]<0,"head continuation"]];
trial["id",TwinTable[{{Null,Null}}],{1,0}];
trial["100",TwinTable[{{Null,{1,0,0}},{{1,0,1},Null}}],{1,0,0}];
Print["S replay detour 2 30 49 79 128 OK"];
