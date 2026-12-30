root=DirectoryName[$InputFileName];
nb=FileNameJoin[{root,"S-Combinator-Demonstration.nb"}];
held=ToExpression[Import[nb,"Text"],InputForm,HoldComplete];
boxes=Cases[held,Cell[BoxData[b_],"Input",___]:>b,Infinity];
flat[s_String]:=s;flat[RowBox[l_List]]:=StringJoin[flat/@l];
program=flat/@boxes;
If[program=!={"Get[FileNameJoin[{NotebookDirectory[],\"WolframLanguage\",\"Companion.wl\"}]]","SCombinatorExplorer[]"},Exit[2]];
start=ToExpression[First[program],InputForm,HoldComplete]/.HoldPattern[NotebookDirectory[]]:>root;
ReleaseHold[start];
If[Head[ToExpression[Last[program]]]=!=DynamicModule,Exit[3]];
If[!TrueQ[Last[orderRun[{1,2}]]===Last[orderRun[{2,1}]]===squareCheck[][[4]]&&Last[squareCheck[]]],Exit[4]];
probe=exampleRun[21604];
If[!AssociationQ[probe]||Values[probe]=!={21604,-94,664,{19386,21226},{{20222,586,2344,1,229}},True},Exit[5]];
If[!TrueQ[ProgressiveCheckS[root]],Exit[6]];
ok[test_,id_]:=If[!TrueQ[test],Print["Check failed ",id];Exit[id]];
ok[checkedBits[""]==={}&&checkedBits["2"]===$Failed&&checkedBits[StringRepeat["0",4097]]===$Failed,7];
ok[makeExample["scan","010101010"]===$Failed,8];
Do[
  z=makeExample["scan",s];a=shortSession[z,16];u=shortSession[z,1];w=shortSession[First[u],15];
  ok[Join[u[[2]],w[[2]]]===a[[2]]===IntegerDigits[FromDigits["1100001001100011",2],2],9];
  ok[Join[u[[3]],Rest[w[[3]]]]===a[[3]]&&First[a[[3]]]===679547&&Last[a[[3]]]===13650366,10];
  ok[Fold[StageS,StageS[],a[[2]]]==={11,{},False}&&MissingQ[TemporalOutput[a[[2]]]]&&!TrueQ[StructuralSignal[a[[1]]]],11],
  {s,{"110","111","100"}}];
Do[expr={{{0,0},0},xx};ok[HeadS[expr]===OuterS[expr]==={{0,xx},{0,xx}}&&LeavesS[HeadS[expr]]-LeavesS[expr]===LeavesS[xx]-1,12],{xx,{0,{0,0},{0,{0,0}}}}];
Do[r=Values[exampleRun[j]];ok[r[[1]]===j&&r[[4]]===Select[{19386,21226},#<=j&]&&r[[5]]===If[j>=20222,{{20222,586,2344,1,229}},{}]&&r[[6]]===False,13],{j,{19386,20221,20222,21226}}];
ok[Head[recorded[]]===Grid&&Last[squareCheck[]]&&orderRun[{1,2}][[2]]=!=orderRun[{2,1}][[2]],14];
Print["Three tapes, staged prefixes, three literal reductions, dispatch cuts and both orders passed."];
Print[$Version];Print[probe];Print["KERNEL PASS. Front end not evaluated."];Exit[0];
