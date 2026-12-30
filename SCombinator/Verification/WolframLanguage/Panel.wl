(* Run from an extracted copy. Only a button builds a seed. *)
With[{base=DirectoryName[$InputFileName]},
 Get[FileNameJoin[{base,"Fixed50.wl"}]];
 Get[FileNameJoin[{base,"Progressive.wl"}]];
 demoRoot=DirectoryName[base]];
Clear[checkedBits,makeExample,shortSession,squareCheck,recorded,panel];
checkedBits[s_String]:=If[StringLength[s]<=4096&&StringMatchQ[s,RegularExpression["[01]*"]],ToCharacterCode[s]-48,$Failed];
makeExample[name_,s_String]:=Module[{x=checkedBits[s],m},
 If[x===$Failed||Length[x]>8,Return[$Failed]];
 m=Switch[name,"scan",{{Null,{1,0,0}},{{1,0,1},Null}},"halt",{{Null,Null}},_,Return[$Failed]];
 StartS[CompileFixed[TwinTable[m],x]]];
shortSession[z_Association,k_Integer]/;1<=k<=64:=Module[{t=z,bits={},mass={z["Leaves"]},b,u},
 Do[b=GrowthParity[t];u=AdvanceS[t,1];
 If[!AssociationQ[u]||Mod[u["Leaves"]-t["Leaves"],2]=!=b,Return[$Failed,Module]];
 AppendTo[bits,b];AppendTo[mass,u["Leaves"]];t=u,{k}];
 {t,bits,mass}];
squareCheck[]:=Module[{v={{{0,0},0},0},x,p={{1,2},{2}},a,b,c},
 x={{0,v},v};a=BatchS[x,Take[p,1]];b=BatchS[x,Drop[p,1]];c=BatchS[x,p];
 {x,a,b,c,c===BatchS[a,Drop[p,1]]===BatchS[b,Take[p,1]]&&a=!=b&&c=!=$Failed}];
recorded[]:=Module[{dir=FileNameJoin[{demoRoot,"Evidence"}],a,b,c},
 a=Import[FileNameJoin[{dir,"Status.json"}],"RawJSON"];
 b=Import[FileNameJoin[{dir,"Long110.json"}],"RawJSON"]["final"];
 c=Import[FileNameJoin[{dir,"Long111.json"}],"RawJSON"]["final"];
 If[!AssociationQ[a]||!AssociationQ[b]||!AssociationQ[c],Return["Missing evidence"]];
 Grid[Prepend[Table[With[{e=If[i=="110",b,c]},
 {i,e["events"][[1,1]],e["first"],e["word"],e["N"],If[MemberQ[a["complete"],i],"Node + Wolfram","Node"]}],{i,{"110","111"}}],
 {"Tape","Provisional","Validated","Raw word","Last step","Complete"}],Frame->All]];
panel[]:=DynamicModule[{name="scan",input="110",state=None,bits={},mass={},msg="Build a seed.",read="",v={{{0,0},0},0},t},
 TabView[{
 "One rule"->Column[{"0 denotes S. A pair denotes application. Only the displayed redex contracts.",
 "S f g x  ->  (f x) (g x)",Dynamic[Grid[{{"Term",v},{"H",HeadS[v]},{"LO",OuterS[v]},{"Leaf increment",LeavesS[HeadS[v]]-LeavesS[v]}}]],
 "In this miniature the increment is zero. It has no compiled output protocol.",
 "Where H is undefined LO may still act inside an argument.",With[{u={0,{{{0,0},0},0}}},{u,HeadS[u],OuterS[u]}]}],
 "Live seed"->Column[{
 Row[{PopupMenu[Dynamic[name],{"scan"->"Scan (110, 111 or 100)","halt"->"Halt (empty or 10)"}],"  Binary input  ",InputField[Dynamic[input],String,FieldSize->10]}],
 Button["Build / reset",state=makeExample[name,input];bits={};mass={};msg=If[AssociationQ[state],mass={state["Leaves"]};"Ready. Rebuild after changing input.","Use at most eight binary digits."],Method->"Queued"],
 Row[Table[With[{k=i},Button["+"<>ToString[k],If[AssociationQ[state]&&Length[bits]+k<=256,
 t=shortSession[state,k];If[ListQ[t],state=t[[1]];bits=Join[bits,t[[2]]];mass=Join[mass,Rest[t[[3]]]];msg="Live head steps. LO agrees while the head redex exists.",msg="Step failed."],msg="Build or reset first. Limit 256."],Method->"Queued"]],{i,{1,16,64}}]],
 Dynamic[msg],Dynamic[If[AssociationQ[state],Column[{ObserveS[state],Row[{"Structural raw word   ",StructuralOutput[state]}],
 Row[{"Parity raw word   ",TemporalOutput[bits]}],If[bits==={},"",Column[{ListPlot[Transpose[{Range[0,Length[bits]],mass}],AxesLabel->{"step","leaves"},ImageSize->340],
 ArrayPlot[{bits},ColorRules->{1->Black,0->LightGray},AspectRatio->.08,ImageSize->340]}]]}],""]],
 Button["Copy live bits to parity tab",read=StringJoin[ToString/@bits]]}],
 "Parity only"->Column[{"This reader receives only the supplied bits, starting with the first increment.",
 InputField[Dynamic[read],String,FieldSize->42],
 Dynamic[With[{u=checkedBits[read]},If[u===$Failed,"Use 0 and 1 only, up to 4096 bits.",{Fold[StageS,StageS[],u],TemporalOutput[u]}]]],
 "The triple gives state, provisional letters and commit. A final window alone cannot replay a full run."}],
 "Progressive"->ProgressiveTabS[demoRoot],
 "Records"->Column[{"Archived observations. No simulation runs here.",recorded[],
 "100 has no signal in 16,777,216 steps. Its infinite run follows from the tape invariant.",
 "The flat step leaves the validated tree. The final count includes 128 more steps.",
 "Cumulative increases from validation at offsets 0 through 128",
 ListPlot[Transpose[{Range[0,128],Prepend[Accumulate[Take[Import[FileNameJoin[{demoRoot,"Evidence","Blind.json"}],"RawJSON"]["increments"],128]],0]}],ImageSize->360]}],
 "Two occurrences"->Column[{"A small physical commutation, independent of the compiled example.",
 "Paths {1,2} and {2}. The rows show the start, each intermediate, the joint result and equality.",
 Grid[Map[List,squareCheck[]]]}]}]]
