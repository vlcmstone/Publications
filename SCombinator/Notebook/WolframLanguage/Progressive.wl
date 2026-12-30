(* Appendix E. A binary list in chronological order, ending at the current increment. *)
Clear[ProgressiveEventS, ProgressiveSampleS, ProgressiveCheckS, ProgressiveTabS];
ProgressiveEventS[bits_List] := Module[{w, sig, c},
 If[!VectorQ[bits, (# === 0 || # === 1) &] && bits =!= {}, Return[$Failed]];
 If[Length[bits]<53738, Return["Waiting"]];
 w=Take[bits,-53738];
 If[Take[w,-11]==={0,0,0,1,1,1,0,1,1,1,1},Return["End"]];
 sig=IntegerDigits[FromDigits["11100111001100110",2],2,17];
 If[!MemberQ[{sig,1-sig},Take[w,-17]],Return["Silent"]];
 c=Last[w];
 If[w[[53738-{1698,49537,51395}]]===ConstantArray[c,3],
    BitXor[c,First[w]],"Silent"]
];
ProgressiveSampleS[root_,file_String]:=Module[{s,w},
 s=Import[FileNameJoin[{root,"Evidence","Windows",file}],"Text"];
 If[!StringQ[s],Return[$Failed]];
 w=ToCharacterCode[StringTrim[s]]-48;
 If[Length[w]=!=53738,Return[$Failed]];
 ProgressiveEventS[w]
];
$ProgressiveCasesS={
 {"First one","repeat",167101666,1},{"Second one","repeat",350393848,1},
 {"Zero, moving right","zero",156054953,0},{"Absent cell, moving left","left",149079906,0},
 {"Explicit zero, moving left","silent",180000000,"Silent"},{"End signal","halt",65342782,"End"},
 {"After the signal","halt",65342898,"Silent"}};
ProgressiveCheckS[root_]:=And@@Map[Function[row,
 ProgressiveSampleS[root,"window-"<>row[[2]]<>"-"<>ToString[row[[3]]]<>".txt"]===row[[4]]],$ProgressiveCasesS];
ProgressiveTabS[root_]:=DynamicModule[{selected=1},
 Column[{"Recorded growth, live decoding. Choose the end of a 53,738-bit window.",
 PopupMenu[Dynamic[selected],MapIndexed[(First[#2]->First[#1])&,$ProgressiveCasesS]],
 Dynamic[With[{r=$ProgressiveCasesS[[selected]]},Grid[{
 {"Run",r[[2]]},{"Step",r[[3]]},
 {"Local event",ProgressiveSampleS[root,"window-"<>r[[2]]<>"-"<>ToString[r[[3]]]<>".txt"]}},Alignment->Left]],TrackedSymbols:>{selected}],
 "Silent applies only to this step. End is twelve steps after validation.",
 "The recorded windows come from small files. No long reduction runs here."}]];
