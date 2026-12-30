(* All executable examples use local files from the extracted supplement.
   Opening the notebook does not evaluate these definitions. *)
With[{dir=DirectoryName[$InputFileName]},Get[FileNameJoin[{dir,"Panel.wl"}]]];
Clear[compactRows,exampleTape,exampleRun,orderRun,SCombinatorExplorer];
compactRows[]:=Module[{text,hex,bits,pos=1,act,t,next,n,q,k,rows},
 text=Import[FileNameJoin[{demoRoot,"Extensions","Producer","Compact.hex"}],"Text"];
 If[!StringQ[text],Return[$Failed]];
 hex=StringDelete[text,WhitespaceCharacter];
 If[StringLength[hex]=!=16638||!StringMatchQ[hex,RegularExpression["[0-9a-fA-F]+"]],Return[$Failed]];
 bits=Flatten[IntegerDigits[FromDigits[#,16],2,4]&/@Characters[hex]];
 next[]:=If[pos<=Length[bits],bits[[pos++]],Throw[$Failed]];
 act[]:=Module[{w,d,first=True},
   If[next[]===1,Return[Null]];
   w=next[];If[next[] =!= 0,Throw[$Failed]];d=2 next[]-1;q=0;
   While[next[]===0,k=next[];If[first&&k===0,Throw[$Failed]];
    first=False;q=2 q+k;If[q>=828,Throw[$Failed]]];
   {q,w,d}];
 Catch[rows=Table[act[],{3312}];
   If[pos=!=66553||rows[[1;;-1;;2]]=!=rows[[2;;-1;;2]],Throw[$Failed]];
   rows]];
exampleTape[]:=Module[{v={1,1,1,1,1,1,0,0,0,0,1},src,h},
 src=Join[ConstantArray[0,Length[v]],{1},v];
 h=Join[{1,1,0,1},ConstantArray[0,9],Flatten[Join[{0,1,1,#},ConstantArray[0,9]]&/@Prepend[src,1]]];
 Join[Flatten[{1,#}&/@h],{0,1,1}]];
(* This is the binary file, not a head reducer. Position zero is the
   first input cell. The right extent counts explicitly written zeros. *)
exampleRun[limit_Integer]/;0<=limit<=21604:=Module[
 {rows=compactRows[],seed=exampleTape[],tape,q=0,h=0,n=0,edge,offset=22000,
  a,row,events={},cuts={},halted=False,cell},
 If[rows===$Failed||Length[seed]=!=653,Return[$Failed]];
 tape=ConstantArray[0,45000];edge=Length[seed];
 tape[[offset;;offset+edge-1]]=seed;
 While[True,
  If[q===96&&h===-2,AppendTo[cuts,n]];
  a=4 q+2 tape[[offset+h]];row=rows[[a+1]];
  If[row===Null,halted=True;Break[]];
  If[n===limit,Break[]];
  If[h===edge,AppendTo[events,{n+1,q,a,row[[2]],row[[1]]}];edge++];
  tape[[offset+h]]=row[[2]];h+=row[[3]];q=row[[1]];n++];
 <|"Moves"->n,"Position"->h,"State"->q,"Dispatch cuts"->cuts,
   "Events (move, state, address, bit, next)"->events,"Halted"->halted|>];
orderRun[order_List]:=Module[{v={{{0,0},0},0},p={{1,2},{2}},x},
 x={{0,v},v};FoldList[BatchS[#1,{p[[#2]]}]&,x,order]];
SCombinatorExplorer[]:=DynamicModule[{limit=20222,result="Choose a cut and run.",order={1,2}},
 Column[{
 Style["BINARY INTERPRETER",Bold],
 "One source step emits 1. This run decodes the actual 828-state file. Each count below is a binary move.",
 Row[{PopupMenu[Dynamic[limit],{19386->"First dispatch",20221->"Before send",20222->"Send",21226->"Next dispatch",21604->"File halt"}],
 Button["Run to cut",result=exampleRun[limit],Method->"Queued"],
 Button["Reset",limit=20222;result="Choose a cut and run."]}],
 Dynamic[If[AssociationQ[result],Grid[KeyValueMap[List,result],Alignment->Left],result],TrackedSymbols:>{result}],
 Style["LIVE S REDUCTION",Bold],
 "These small occurrence paths are independent. Compare either order with one parallel step.",
 SetterBar[Dynamic[order],{{1,2}->"Left then right",{2,1}->"Right then left"}],
 Dynamic[With[{r=orderRun[order]},Column[{Grid[MapIndexed[{First[#2]-1,#1}&,r],Alignment->Left],
 Row[{"Same joint tree   ",Last[r]===squareCheck[][[4]]}]}]],TrackedSymbols:>{order}],
 Style["LIVE S REDUCTION  /  RECORDED S REPLAY",Bold],
 "Live seed runs at most 256 head steps. Records and Progressive read saved data. They do not execute the large interpreter in S.",
 panel[]}]];
