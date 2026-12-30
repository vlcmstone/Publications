Get[FileNameJoin[{DirectoryName[$InputFileName],"Panel.wl"}]];
ok[x_]:=If[!TrueQ[x],Print["FAIL"];Exit[1]];
ok[checkedBits["2"]===$Failed&&checkedBits[""]==={}];
ok[Last[squareCheck[]]];
Do[a=shortSession[makeExample["scan",i],16];
ok[a[[2]]===IntegerDigits[FromDigits["1100001001100011",2],2]&&Last[a[[3]]]===13650366&&
 MissingQ[TemporalOutput[a[[2]]]]&&!TrueQ[StructuralSignal[a[[1]]]]],{i,{"110","111","100"}}];
ok[Head[recorded[]]===Grid];ok[Head[panel[]]===DynamicModule];
Print["Kernel checks passed. Front end not tested."];Exit[0];