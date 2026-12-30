(* Pure S terms for the fixed fifty-row controller.
   State and lane numbers start at zero. Literals use 0 for S and {f,x}
   for application. In an immutable table, vertex 1 denotes S.
   No file is needed to construct a seed or evaluate it. *)
BeginPackage["Fixed50`"];
EncodeChannel::usage="Construct E(w) directly from a binary channel w, including {}.";
ProgramInput::usage="ProgramInput[M,p,x] builds the seed for the compiled literal bridge, using a paired table M.";
Accept9::usage="Nine-state structural acceptance on a literal tree, a seed or an immutable checkpoint.";
ShapeS::usage="Exact numbers of tree nodes, leaves and height on a seed, without unfolding it.";
StageS::usage="Streaming 106-state transducer. StageS[state,bit] consumes just one growth parity.";
LetterS::usage="One increment bit and a pair of finite states give the next pair and an event. Zero is silent, 1 or 2 sends a bit, 3 commits.";
Cell48::usage="One raw tape bit advances the complete-cell structural reader, including off the compiler image.";
FusedRead::usage="Read the final literal word from a small tree or a StartS checkpoint without constructing the intermediate tape.";
LiteralResult::usage="At structural validation, recover only complete cells of the framed Partrec output.";
ParityResult::usage="Early 39-phase adapter on literal outputs. On incomplete non-literals use CompleteParityResult.";
CellLetterS::usage="One increment bit advances the 106 x 48 complete-cell reader. The validation event passes through immediately.";
CompleteParityResult::usage="Read only increment bits. At validation return the complete cells of any raw tape.";
PackLiteralS::usage="Intern the applications of a small literal tree in a rooted table.";
UnpackLiteralS::usage="Unfold a trusted seed or checkpoint only below the explicit 128-leaf cap.";
BatchSharedS::usage="BatchSharedS[z,paths] contracts a disjoint set of occurrence addresses on a trusted seed or checkpoint. Returns a new rooted table.";
BatchS::usage="On a small literal tree, contract a family of disjoint occurrence addresses. 1 left, 2 right.";
HeadS::usage="One head contraction. None if no head redex.";
OuterS::usage="One leftmost outermost contraction. None if normal.";
StepsS::usage="All single redex addresses and reducts. Addresses use 1 left, 2 right.";
LeavesS::usage="Count unfolded S leaves exactly.";
SignalS::usage="Test for a literal flag at rank three or later.";
ReadS::usage="Stream all validated notes in outer to inner order.";
FlatS::usage="Does the next head contraction duplicate a leaf?";
SerializeS::usage="SerializeS[tm,p] returns the program bits for two choices per record. Null halts.";
SeedS::usage="SeedS[tm,p,bits] constructs the pure S seed for a program and a raw tape.";
FrameS::usage="FrameS[bits] prepends 1 to each binary datum.";
StartS::usage="StartS[seed] initializes an immutable stack and the absolute parity reader.";
AdvanceS::usage="AdvanceS[checkpoint,n] returns the next checkpoint after n genuine H steps.";
ObserveS::usage="ObserveS[checkpoint] reads the current head spine independently of parity.";
ForkS::usage="ForkS[checkpoint] separates the two actual writer calls at a validated 8.";
SampleS::usage="SampleS[parities] transduces absolute leaf parities, including the seed.";
ChangesS::usage="ChangesS[bits] consumes leaf count differences modulo two. No seed bit.";
ChangesTableS::usage="The fixed joint 111-state table on leaf increments.";
SmallTableS::usage="106-state reader for the raw word and validation from increment parities.";
TableS::usage="The fixed finite absolute-parity Mealy table.";
SaveRelayS::usage="SaveRelayS[state,path,id] writes an inert checkpoint and returns a receipt.";
LoadRelayS::usage="LoadRelayS[path,receipt] checks the saved state and restores exact counts.";
WordTableS::usage="97-state word projection on increments.";
UniversalTable::usage="50 fixed rows with tags, 0-based stack indices.";
EncodeProgram::usage="EncodeProgram[M,p] encodes a nonempty binary table with start p (default 0).";
LiteralBits::usage="LiteralBits[x] encodes the word for the formal Partrec bridge.";
StripBits::usage="Select positions 29,42,... in complete cells of a structural result, numbered from zero.";
EncodeInput::usage="Pair framing 1,b, absent tape symbols are zero.";
CompileFixed::usage="CompileFixed[M,raw] uses state 0 and a raw tape.";
HeadStep::usage="Single literal head step, or a step on a StartS checkpoint.";
StructuralSignal::usage="Read the signal on a literal tree or checkpoint.";
StructuralOutput::usage="Return the word or Missing before validation.";
GrowthParity::usage="Bit of the next increment, from the duplicated argument only.";
TemporalOutput::usage="Return the validated output on a finite list of increment bits.";
CollectS::usage="Rebuild the reachable part of an immutable checkpoint.";
RunShared::usage="Run a given number of H steps in batches, periodically collecting.";
TwinTable::usage="Duplicate each deterministic action into a pair.";
Begin["`Private`"];
dir=DirectoryName[$InputFileName];
rows={{0,Null,0,{},0,2,3},{64,"load",1,{{"restore",{Null,-1,Null,Null,Null}}},1,2,0},{66,"load",1,{{"load",{0,-2,Null,Null,Null}}},3,2,0},{67,"load",1,{{"load",{1,-2,Null,Null,Null}}},0,2,0},{51,"restore",0,{{"restore",{-1,Null,Null,Null,0}}},1,2,0},{52,"restore",0,{{"restore",{-1,Null,Null,Null,1}}},2,2,0},{11,"dec",3,{{"dec",{0,Null,Null,-1,Null}}},1,2,0},{12,"dec",3,{{"clear",{Null,Null,Null,-1,Null}}},2,2,0},{13,"clear",4,{{"undo",{Null,Null,Null,0,Null}}},0,2,0},{14,"undo",0,{{"undo",{-1,Null,Null,1,Null}}},1,2,0},{15,"undo",0,{{"skip",{Null,Null,Null,Null,Null}}},0,2,0},{20,"skip",4,{{"sb",{0,Null,Null,Null,-1}}},1,2,0},{21,"skip",4,{{"dec",{1,Null,Null,Null,-1}}},0,2,0},{28,"sb",4,{{"skip",{0,Null,Null,Null,-1}}},1,2,0},{29,"sb",4,{{"skip",{1,Null,Null,Null,-1}}},0,2,0},{10,"dec",3,{{"flush",{Null,Null,Null,Null,Null}}},0,2,0},{17,"flush",0,{{"flush",{-1,Null,Null,Null,Null}}},1,2,0},{18,"flush",0,{{"choose",{Null,Null,Null,Null,Null}}},0,2,0},{6,"scan",1,{{"fork",{Null,Null,Null,0,Null}}},1,2,0},{7,"scan",4,{{"fork",{Null,Null,Null,1,Null}}},0,2,0},{8,"fork",4,{{"dec",{Null,Null,Null,0,Null}},{"dec",{Null,Null,Null,1,Null}}},0,2,0},{30,"choose",4,{{"write",{0,Null,Null,Null,-1}}},1,2,0},{31,"choose",4,{{"more",{1,Null,Null,Null,-1}}},0,2,0},{32,"drop0",1,{{"dir0",{0,-1,Null,Null,-1}}},2,2,0},{62,"drop1",1,{{"dir1",{0,-1,Null,Null,-1}}},2,2,0},{33,"drop0",1,{{"dir0",{0,Null,Null,Null,-1}}},0,2,0},{63,"drop1",1,{{"dir1",{0,Null,Null,Null,-1}}},0,2,0},{35,"write",4,{{"drop0",{0,Null,Null,Null,-1}}},1,2,0},{36,"write",4,{{"drop1",{1,Null,Null,Null,-1}}},0,2,0},{37,"dir0",4,{{"prev",{0,0,Null,Null,-1}}},1,2,0},{38,"dir0",4,{{"pairs",{1,Null,0,Null,-1}}},0,2,0},{39,"dir1",4,{{"prev",{0,1,Null,Null,-1}}},1,2,0},{40,"dir1",4,{{"pairs",{1,Null,1,Null,-1}}},0,2,0},{43,"prev",2,{{"pairs",{Null,0,-1,Null,Null}}},1,2,0},{44,"prev",2,{{"pairs",{Null,1,-1,Null,Null}}},2,2,0},{42,"prev",2,{{"pairs",{Null,0,Null,Null,Null}}},0,2,0},{45,"pairs",4,{{"bit",{0,Null,Null,Null,-1}}},1,2,0},{46,"pairs",4,{{"restore",{1,Null,Null,Null,-1}}},0,2,0},{47,"bit",4,{{"pairs",{0,Null,Null,0,-1}}},1,2,0},{48,"bit",4,{{"pairs",{1,Null,Null,1,-1}}},0,2,0},{50,"restore",0,{{"scan",{Null,Null,Null,Null,Null}}},0,2,0},{53,"more",1,{{"end",{Null,Null,Null,Null,Null}}},1,2,0},{54,"more",4,{{"emit",{Null,-1,Null,Null,Null}}},0,2,0},{55,"emit",1,{{"emit+",{Null,Null,Null,Null,Null}}},2,2,0},{56,Null,0,{},0,2,2},{57,"emit",1,{{"end",{Null,Null,Null,Null,Null}}},0,0,0},{58,"emit+",1,{{"more",{Null,-1,Null,Null,Null}}},1,0,0},{59,Null,0,{},0,2,2},{60,"emit+",4,{{"more",{Null,-1,Null,Null,Null}}},0,1,0},{61,Null,0,{},0,2,2}};
TableS={{{0,2},{0,3}},{{0,4},{0,5}},{{0,6},{0,7}},{{0,8},{0,5}},{{0,9},{0,7}},{{0,4},{0,10}},{{0,6},{0,11}},{{0,12},{0,5}},{{0,4},{0,13}},{{0,14},{0,7}},{{0,6},{0,15}},{{0,12},{0,16}},{{0,14},{0,17}},{{0,18},{0,13}},{{0,19},{0,15}},{{0,20},{0,7}},{{0,6},{0,21}},{{0,22},{0,5}},{{0,4},{0,23}},{{0,24},{0,13}},{{0,25},{0,15}},{{0,12},{0,26}},{{0,14},{0,27}},{{0,28},{0,5}},{{0,4},{0,29}},{{0,30},{0,7}},{{0,6},{0,31}},{{0,32},{0,5}},{{0,33},{0,7}},{{0,4},{0,34}},{{0,6},{0,35}},{{0,12},{0,36}},{{0,37},{0,13}},{{0,14},{0,38}},{{0,39},{0,15}},{{0,40},{0,7}},{{0,41},{0,5}},{{0,6},{0,42}},{{0,4},{0,43}},{{0,44},{0,13}},{{0,12},{0,45}},{{0,46},{0,15}},{{0,14},{0,47}},{{0,48},{0,5}},{{0,49},{0,7}},{{0,4},{0,50}},{{0,6},{0,51}},{{0,32},{0,52}},{{0,53},{0,34}},{{0,33},{0,54}},{{0,55},{0,35}},{{0,56},{0,7}},{{0,57},{0,5}},{{0,6},{0,58}},{{0,4},{0,59}},{{0,60},{0,13}},{{0,12},{0,61}},{{0,62},{0,15}},{{0,14},{0,63}},{{0,64},{0,5}},{{0,65},{0,7}},{{0,4},{0,64}},{{0,6},{0,65}},{{0,66},{0,3}},{{0,2},{0,67}},{{0,68},{0,69}},{{0,70},{0,71}},{{0,72},{0,69}},{{0,73},{0,71}},{{0,68},{0,74}},{{0,70},{0,75}},{{0,76},{0,69}},{{0,68},{0,77}},{{0,78},{0,71}},{{0,70},{0,79}},{{0,76},{0,80}},{{0,78},{0,81}},{{0,82},{0,77}},{{0,83},{0,79}},{{0,84},{0,71}},{{0,70},{0,85}},{{0,86},{0,69}},{{0,68},{0,87}},{{0,88},{0,77}},{{0,89},{0,79}},{{0,76},{0,90}},{{0,78},{0,91}},{{0,92},{0,69}},{{0,68},{0,93}},{{0,94},{0,71}},{{0,70},{0,95}},{{0,96},{0,69}},{{0,97},{0,71}},{{0,68},{0,98}},{{0,70},{0,99}},{{0,76},{0,100}},{{0,101},{0,77}},{{0,78},{0,102}},{{0,103},{0,79}},{{0,104},{0,71}},{{0,105},{0,69}},{{0,70},{0,106}},{{0,68},{0,107}},{{0,108},{0,77}},{{0,76},{0,109}},{{0,110},{0,79}},{{0,78},{0,111}},{{0,112},{0,69}},{{0,113},{0,71}},{{0,68},{0,114}},{{0,70},{0,115}},{{0,96},{0,116}},{{0,117},{0,98}},{{0,97},{0,118}},{{0,119},{0,99}},{{0,120},{0,71}},{{0,121},{0,69}},{{0,70},{0,122}},{{0,68},{0,123}},{{0,124},{0,77}},{{0,76},{0,125}},{{0,126},{0,79}},{{0,78},{0,127}},{{0,128},{0,69}},{{0,129},{0,71}},{{0,68},{0,128}},{{0,70},{0,129}},{{0,130},{1,3}},{{1,2},{0,131}},{{0,132},{0,133}},{{0,134},{0,135}},{{0,136},{0,133}},{{0,137},{0,135}},{{0,132},{0,138}},{{0,134},{0,139}},{{0,140},{0,133}},{{0,132},{0,141}},{{0,142},{0,135}},{{0,134},{0,143}},{{0,140},{0,144}},{{0,142},{0,145}},{{0,146},{0,141}},{{0,147},{0,143}},{{0,148},{0,135}},{{0,134},{0,149}},{{0,150},{0,133}},{{0,132},{0,151}},{{0,152},{0,141}},{{0,153},{0,143}},{{0,140},{0,154}},{{0,142},{0,155}},{{0,156},{0,133}},{{0,132},{0,157}},{{0,158},{0,135}},{{0,134},{0,159}},{{0,160},{0,133}},{{0,161},{0,135}},{{0,132},{0,162}},{{0,134},{0,163}},{{0,140},{0,164}},{{0,165},{0,141}},{{0,142},{0,166}},{{0,167},{0,143}},{{0,168},{0,135}},{{0,169},{0,133}},{{0,134},{0,170}},{{0,132},{0,171}},{{0,172},{0,141}},{{0,140},{0,173}},{{0,174},{0,143}},{{0,142},{0,175}},{{0,176},{0,133}},{{0,177},{0,135}},{{0,132},{0,178}},{{0,134},{0,179}},{{0,160},{0,180}},{{0,181},{0,162}},{{0,161},{0,182}},{{0,183},{0,163}},{{0,184},{0,135}},{{0,185},{0,133}},{{0,134},{0,186}},{{0,132},{0,187}},{{0,188},{0,141}},{{0,140},{0,189}},{{0,190},{0,143}},{{0,142},{0,191}},{{0,192},{0,133}},{{0,193},{0,135}},{{0,132},{0,192}},{{0,134},{0,193}},{{0,194},{2,3}},{{2,2},{0,194}},{{0,194},{0,195}},{{0,194},{0,196}},{{0,196},{0,197}},{{0,196},{0,198}},{{0,198},{0,199}},{{0,198},{0,200}},{{0,200},{0,201}},{{0,201},{0,202}},{{0,202},{0,203}},{{0,204},{0,205}},{{0,206},{0,204}},{{0,200},{0,207}},{{0,208},{0,206}},{{0,209},{3,210}},{{0,211},{0,212}},{{0,211},{0,200}},{{0,210},{0,210}},{{0,212},{0,213}},{{3,210},{0,211}},{{0,214},{0,214}},{{0,215},{0,216}},{{0,200},{0,200}},{{0,207},{0,194}}};
ChangesTableS={{{0,2},{0,3}},{{0,4},{0,3}},{{0,2},{0,5}},{{0,6},{0,3}},{{0,2},{0,7}},{{0,6},{0,8}},{{0,9},{0,7}},{{0,2},{0,10}},{{0,11},{0,3}},{{0,12},{0,7}},{{0,6},{0,13}},{{0,14},{0,3}},{{0,2},{0,15}},{{0,16},{0,3}},{{0,2},{0,17}},{{0,6},{0,18}},{{0,19},{0,7}},{{0,2},{0,20}},{{0,21},{0,3}},{{0,22},{0,7}},{{0,6},{0,23}},{{0,24},{0,3}},{{0,2},{0,25}},{{0,16},{0,26}},{{0,27},{0,17}},{{0,2},{0,28}},{{0,29},{0,3}},{{0,30},{0,7}},{{0,6},{0,31}},{{0,32},{0,3}},{{0,2},{0,33}},{{0,34},{0,1}},{{0,1},{0,34}},{{0,35},{0,36}},{{0,37},{0,36}},{{0,35},{0,38}},{{0,39},{0,36}},{{0,35},{0,40}},{{0,39},{0,41}},{{0,42},{0,40}},{{0,35},{0,43}},{{0,44},{0,36}},{{0,45},{0,40}},{{0,39},{0,46}},{{0,47},{0,36}},{{0,35},{0,48}},{{0,49},{0,36}},{{0,35},{0,50}},{{0,39},{0,51}},{{0,52},{0,40}},{{0,35},{0,53}},{{0,54},{0,36}},{{0,55},{0,40}},{{0,39},{0,56}},{{0,57},{0,36}},{{0,35},{0,58}},{{0,49},{0,59}},{{0,60},{0,50}},{{0,35},{0,61}},{{0,62},{0,36}},{{0,63},{0,40}},{{0,39},{0,64}},{{0,65},{0,36}},{{0,35},{0,66}},{{0,67},{1,1}},{{1,1},{0,67}},{{0,68},{0,69}},{{0,70},{0,69}},{{0,68},{0,71}},{{0,72},{0,69}},{{0,68},{0,73}},{{0,72},{0,74}},{{0,75},{0,73}},{{0,68},{0,76}},{{0,77},{0,69}},{{0,78},{0,73}},{{0,72},{0,79}},{{0,80},{0,69}},{{0,68},{0,81}},{{0,82},{0,69}},{{0,68},{0,83}},{{0,72},{0,84}},{{0,85},{0,73}},{{0,68},{0,86}},{{0,87},{0,69}},{{0,88},{0,73}},{{0,72},{0,89}},{{0,90},{0,69}},{{0,68},{0,91}},{{0,82},{0,92}},{{0,93},{0,83}},{{0,68},{0,94}},{{0,95},{0,69}},{{0,96},{0,73}},{{0,72},{0,97}},{{0,98},{0,69}},{{0,68},{0,99}},{{0,100},{2,1}},{{2,1},{0,100}},{{0,101},{0,100}},{{0,102},{0,100}},{{0,102},{0,103}},{{0,102},{0,104}},{{0,105},{0,106}},{{0,105},{0,107}},{{0,102},{0,108}},{{0,109},{0,105}},{{0,104},{3,110}},{{0,111},{0,104}},{{0,110},{0,110}},{{3,110},{0,107}}};
SmallTableS={{{0,3},{0,2}},{{0,3},{0,4}},{{0,5},{0,2}},{{0,3},{0,6}},{{0,7},{0,2}},{{0,8},{0,6}},{{0,7},{0,9}},{{0,10},{0,2}},{{0,3},{0,11}},{{0,7},{0,12}},{{0,13},{0,6}},{{0,3},{0,14}},{{0,15},{0,2}},{{0,3},{0,16}},{{0,17},{0,2}},{{0,18},{0,6}},{{0,7},{0,19}},{{0,20},{0,2}},{{0,3},{0,21}},{{0,7},{0,22}},{{0,23},{0,6}},{{0,3},{0,24}},{{0,25},{0,2}},{{0,26},{0,16}},{{0,17},{0,27}},{{0,28},{0,2}},{{0,3},{0,29}},{{0,7},{0,30}},{{0,30},{0,6}},{{0,32},{0,31}},{{0,1},{0,33}},{{0,33},{0,1}},{{0,34},{0,35}},{{0,36},{0,33}},{{0,34},{0,37}},{{0,38},{0,33}},{{0,39},{0,37}},{{0,38},{0,40}},{{0,41},{0,33}},{{0,34},{0,42}},{{0,38},{0,43}},{{0,44},{0,37}},{{0,34},{0,45}},{{0,46},{0,33}},{{0,34},{0,47}},{{0,48},{0,33}},{{0,49},{0,37}},{{0,38},{0,50}},{{0,51},{0,33}},{{0,34},{0,52}},{{0,38},{0,53}},{{0,54},{0,37}},{{0,34},{0,55}},{{0,56},{0,33}},{{0,57},{0,47}},{{0,48},{0,58}},{{0,59},{0,33}},{{0,34},{0,60}},{{0,38},{0,61}},{{0,61},{0,37}},{{0,63},{0,62}},{{1,1},{0,64}},{{0,64},{1,1}},{{0,65},{0,66}},{{0,67},{0,64}},{{0,65},{0,68}},{{0,69},{0,64}},{{0,70},{0,68}},{{0,69},{0,71}},{{0,72},{0,64}},{{0,65},{0,73}},{{0,69},{0,74}},{{0,75},{0,68}},{{0,65},{0,76}},{{0,77},{0,64}},{{0,65},{0,78}},{{0,79},{0,64}},{{0,80},{0,68}},{{0,69},{0,81}},{{0,82},{0,64}},{{0,65},{0,83}},{{0,69},{0,84}},{{0,85},{0,68}},{{0,65},{0,86}},{{0,87},{0,64}},{{0,88},{0,78}},{{0,79},{0,89}},{{0,90},{0,64}},{{0,65},{0,91}},{{0,69},{0,92}},{{0,92},{0,68}},{{0,94},{0,93}},{{2,1},{0,95}},{{0,95},{2,1}},{{0,96},{0,95}},{{0,97},{0,95}},{{0,97},{0,98}},{{0,97},{0,99}},{{0,101},{0,100}},{{0,97},{0,102}},{{0,101},{0,103}},{{0,99},{3,104}},{{0,105},{0,101}},{{0,104},{0,104}},{{0,106},{0,99}},{{3,104},{0,103}}};
WordTableS={{{0,3},{0,2}},{{0,3},{0,4}},{{0,5},{0,2}},{{0,3},{0,6}},{{0,7},{0,2}},{{0,8},{0,6}},{{0,7},{0,9}},{{0,10},{0,2}},{{0,3},{0,11}},{{0,7},{0,12}},{{0,13},{0,6}},{{0,3},{0,14}},{{0,15},{0,2}},{{0,3},{0,16}},{{0,17},{0,2}},{{0,18},{0,6}},{{0,7},{0,19}},{{0,20},{0,2}},{{0,3},{0,21}},{{0,7},{0,22}},{{0,23},{0,6}},{{0,3},{0,24}},{{0,25},{0,2}},{{0,26},{0,16}},{{0,17},{0,27}},{{0,28},{0,2}},{{0,3},{0,29}},{{0,7},{0,30}},{{0,30},{0,6}},{{0,32},{0,31}},{{0,1},{0,33}},{{0,33},{0,1}},{{0,35},{0,34}},{{0,35},{0,36}},{{0,37},{0,34}},{{0,35},{0,38}},{{0,39},{0,34}},{{0,40},{0,38}},{{0,39},{0,41}},{{0,42},{0,34}},{{0,35},{0,43}},{{0,39},{0,44}},{{0,45},{0,38}},{{0,35},{0,46}},{{0,47},{0,34}},{{0,35},{0,48}},{{0,49},{0,34}},{{0,50},{0,38}},{{0,39},{0,51}},{{0,52},{0,34}},{{0,35},{0,53}},{{0,39},{0,54}},{{0,55},{0,38}},{{0,35},{0,56}},{{0,57},{0,34}},{{0,58},{0,48}},{{0,49},{0,59}},{{0,60},{0,34}},{{0,35},{0,61}},{{0,39},{0,62}},{{0,62},{0,38}},{{0,64},{0,63}},{{1,1},{0,65}},{{0,65},{1,1}},{{0,67},{0,66}},{{0,67},{0,68}},{{0,69},{0,66}},{{0,67},{0,70}},{{0,71},{0,66}},{{0,72},{0,70}},{{0,71},{0,73}},{{0,74},{0,66}},{{0,67},{0,75}},{{0,71},{0,76}},{{0,77},{0,70}},{{0,67},{0,78}},{{0,79},{0,66}},{{0,67},{0,80}},{{0,81},{0,66}},{{0,82},{0,70}},{{0,71},{0,83}},{{0,84},{0,66}},{{0,67},{0,85}},{{0,71},{0,86}},{{0,87},{0,70}},{{0,67},{0,88}},{{0,89},{0,66}},{{0,90},{0,80}},{{0,81},{0,91}},{{0,92},{0,66}},{{0,67},{0,93}},{{0,71},{0,94}},{{0,94},{0,70}},{{0,96},{0,95}},{{2,1},{0,97}},{{0,97},{2,1}},{{0,97},{0,97}}};
If[Dimensions[WordTableS]=!={97,2,2},Abort[]];
If[Dimensions[SmallTableS]=!={106,2,2},Abort[]];
If[Dimensions[ChangesTableS]=!={111,2,2},Abort[]];
If[Dimensions[TableS]=!={216,2,2}||Length[rows]=!=50,Abort[]];
redex[{{{0,f_},g_},x_}]:={{f,x},{g,x}};
redex[_]:=None;
HeadS[0]=None;
HeadS[t:{l_,r_}]:=Module[{x=redex[t]},If[x=!=None,Return[x]];
 x=HeadS[l];If[x===None,None,{x,r}]];
OuterS[0]=None;
OuterS[t:{l_,r_}]:=Module[{x=redex[t]},If[x=!=None,Return[x]];
 x=OuterS[l];If[x=!=None,Return[{x,r}]];x=OuterS[r];If[x===None,None,{l,x}]];
StepsS[t_]:=({#,If[#==={},redex[t],ReplacePart[t,#->redex[Extract[t,#]]]]}&)/@
 Position[t,{{{0,_},_},_},{0,Infinity},Heads->False];
LeavesS[0]=1;
LeavesS[{l_,r_}]:=LeavesS[l]+LeavesS[r];
spine[t_]:=Module[{u=t},Flatten[Reap[While[u=!=0,Sow[{Last[u]}];u=First[u]]][[2]],2]];
literal[b_]:={0,{{0,{{0,If[b==1,{0,{0,0}},0]},0}},0}};
note[{k_,{_,{{0,{_,_}},_}}}]:=Which[k===literal[0],{0},k===literal[1],{1},True,{}];
note[_]:={};
ReadS[t_]:=Flatten[note/@spine[t]];
SignalS[t_]:=Module[{a=spine[t]},Length[a]>=3&&MemberQ[Drop[a,-2],literal[0]]];
FlatS[t_]:=Module[{a=spine[t]},Length[a]>=3&&a[[-3]]===0];
bitsQ[x_]:=ListQ[x]&&AllTrue[x,MemberQ[{0,1},#]&];
FrameS[x_?bitsQ]:=Flatten[({1,#}&/@x)];
SampleS[l_?bitsQ]:=Module[{s=1,o},Flatten[Reap[Do[{o,s}=TableS[[s,b+1]];
 If[o>0,Sow[o]],{b,l}]][[2]]]];
ChangesS[l_?bitsQ]:=Module[{s=1,o},Flatten[Reap[Do[{o,s}=ChangesTableS[[s,b+1]];
 If[o>0,Sow[o]],{b,l}]][[2]]]];
SerializeS[tm_List,p_Integer]:=Module[{n=Length[tm],swap,encode,valid,rom,w},
 valid[e_]:=e===Null||(MatchQ[e,{_Integer,0|1,0|1}]&&0<=First[e]<n);
 If[!(0<=p<n)||!AllTrue[tm,Function[row,ListQ[row]&&Length[row]==2&&
    AllTrue[row,Function[pair,ListQ[pair]&&Length[pair]==2&&AllTrue[pair,valid]]]]],Return[$Failed]];
 swap[j_]:=Which[j==0,p,j==p,0,True,j];
 encode[Null]={1};
 encode[{j_,c_,d_}]:=Join[{0,c,0,d},If[swap[j]==0,{},Flatten[({0,#}&/@IntegerDigits[swap[j],2])]],{1}];

 rom=Flatten[Table[encode[tm[[1+swap[i],b,h]]],{i,0,n-1},{b,2},{h,2}]];
 rom];

SeedS[tm_List,p_Integer,x_?bitsQ]:=Module[{rom=SerializeS[tm,p],z},
 If[rom===$Failed,Return[$Failed]];
 z=EncodeChannel[Join[FrameS[rom],{0},x]];
 If[AssociationQ[z],Append[z,"ROM"->rom],$Failed]];
ProgramInput[tm_List,p_Integer,x_?bitsQ]:=SeedS[tm,p,FrameS[LiteralBits[x]]];
EncodeChannel[stream_?bitsQ]:=Module[{top=1,mk,leaf=1,count,h1,h2,
 one,two,del,tt,ff,ww,aa,bb,cc,base,inst,op,rep,width,off,mass,tile,pair,bottom,
 lay,mark,tag,probe,ctrl,wr,ask,save,ds,rhs,root,branches,choices,id,z,k,i,heap,eight},
 count[1]=1;h1[1]=7;h2[1]=11;
 mk[l_Integer,r_Integer]:=mk[l,r]=Module[{j=++top},
   count[j]=count[l]+count[r];
   h1[j]=Mod[1009 h1[l]+104729 h1[r]+43,2147483647];
   h2[j]=Mod[8191 h2[l]+524287 h2[r]+193,2147483629];
   Sow[{l,r}];j];
 one[u_]:=mk[leaf,u];two[u_]:=one[one[u]];del[u_]:=one[two[u]];
 inst[u_,v_]:=Fold[mk[two[#1],#2]&,u,Reverse[v]];
 op[u_,v_]:=Fold[inst[#1,{leaf,tt,del[#2]}]&,u,v];
 rep[u_,n_]:=If[n<0,Throw[$Failed],ConstantArray[u,n]];
 width[q_]:=width[q]=Table[If[AnyTrue[choices,Function[f,f[[1]]===q&&
   MemberQ[{0,1},f[[2,j]]]]],7,2],{j,5}];
 off[v_,j_]:=Total[Take[v,j]];
 mass[u_,n_]:=Which[n<2,rep[u,n],OddQ[n],{op[u,mass[u,Quotient[n-1,2]]]},
   True,Append[mass[u,n-1],u]];
 tile[h_,s_,k0_,r_:1,em_:Automatic]:=Module[{e=If[em===Automatic,op[aa,rep[aa,s]],em],v},
   If[!(0<=s<k0)||h<0,Throw[$Failed]];
   v=op[bb,Join[mass[bb,h+s+1],{cc},rep[bb,r],{e}]];
   Join[{v},rep[bb,s],rep[aa,h+r+k0-s]]];
 pair[b_]:=pair[b]=
   If[b==1,
    Join[{op[aa,{op[bb,{cc,bb}]}]},rep[aa,4],
         {op[aa,{op[bb,{op[bb,{bb}]}],cc,op[aa,{aa}]}]},rep[aa,4]],
    Join[{op[bb,{op[bb,{bb}],cc,aa}]},rep[aa,3],
         {op[aa,{op[aa,{op[bb,{bb}]}],cc,aa}]},rep[aa,5]]];
 bottom[n_]:=Join[tile[1,1,2],tile[2,0,3],tile[2+n,2,3]];
 lay[q_,ed_,init_,prev_]:=Module[{now=width[q],old=width[prev],m=Length[rows],w={},plan={},
    gap=1,add,j,h,r,v,u,push,e,s,pad={},out={},last=0,echo=0,extra,pre,post,b,at,seg},
   (* All offsets inside plan are zero-based, with exclusive slice ends. *)
   seg[f_,t_]:=Take[Drop[w,f],t-f];
   add[u0_,v0_,body_]:=(AppendTo[plan,{gap,Length[w],Length[w]+Length[body]-u0-v0,u0,v0}];
      w=Join[w,body];gap=0);
   Do[If[rows[[j,2]]=!=q,gap++;Continue[]];
      w=Join[w,rep[aa,gap]];
      h=m-j+off[now,rows[[j,3]]];r={1,3,6,8}[[1+rows[[j,5]]]];
      v=op[bb,Join[mass[bb,h],{cc},rep[bb,r],{cc,bb}]];
      add[h+1,r+1,Join[{v},rep[aa,h+r+2]]],{j,2,m}];
   w=Join[w,rep[aa,gap]];
   Do[u=If[init,Null,ed[[j+1]]];push=MemberQ[{0,1},u];
      h=Total[now]-off[now,j]-1+If[init,Switch[j,4,9,1,18,_,0],m+off[old,j]];
      r=Switch[u,-2,11,-1,6,_,1];s=If[push,6,1];
      e=If[push,op[aa,Join[
        If[u==1,{op[aa,{aa,aa}],bb,aa},{aa,op[aa,{aa,aa}]}],pair[u]]],op[aa,{aa}]];
      add[h+1,r,Take[tile[h,s,now[[j+1]],r,e],s+h+r+2]];
      w=Join[w,rep[aa,now[[j+1]]-1-s]],{j,0,4}];
   If[init,Return[Join[w,{aa},tile[1,0,2],tile[2,1,3],tile[3,2,3],{aa},
      bottom[1],{aa},Flatten[pair/@stream],bottom[0],{aa}]]];
   Do[{gap,b,at,pre,post}=plan[[j]];
      extra=Min[Max[0,gap-1],pre-echo];
      pad=Join[pad,If[j==1,mass[aa,pre-echo-extra],rep[aa,pre-echo-extra]],rep[aa,post]];
      echo=Min[pre-1,If[j<Length[plan],plan[[j+1,4]],0]];
      out=Join[out,seg[last,b-gap],If[extra>0,{op[aa,mass[aa,extra]]},{}],
        rep[aa,gap-If[extra>0,extra+1,0]],seg[b,at],{op[aa,mass[aa,echo]]},rep[aa,pre-1-echo]];
      last=at+pre,{j,Length[plan]}];
   op[aa,Join[pad,out,Drop[w,last]]]];
 tag[v_]:=one[mk[one[mk[one[v],leaf]],leaf]];
 mark[j_]:=tag[Nest[one,tt,j+24]];
 probe[n_]:=Fold[If[#2==0,mk[one[#1],tt],mk[two[#1],ff]]&,aa,
   Reverse[IntegerDigits[If[n==2,111,223],2,If[n==2,9,10]]]];
 choices=Flatten[rows[[All,4]],1];
 heap=Reap[
   Sow[{1,1}];tt=one[leaf];ff=mk[tt,leaf];ww=del[leaf];aa=mk[one[ff],tt];
   base=mk[one[mk[one[tt],leaf]],leaf];bb=inst[base,{ww}];cc=inst[base,{one[ff]}];
   ctrl=mk[mk[mk[mk[ff,leaf],ff],ff],tag[leaf]];
   Do[id=rows[[i,1]];z=rows[[i,7]];
      branches=If[z==0&&i>1,Map[lay[#[[1]],#[[2]],False,rows[[i,2]]]&,rows[[i,4]]],{aa}];
      wr=If[Length[branches]==1,First[branches],mk[one[First[branches]],Last[branches]]];
      If[MemberQ[{8,37,38,39,40,47,48,50},id],wr=mk[one[wr],mark[id]]];
      k=rows[[i,6]];If[k<2,wr=mk[one[wr],tag[If[k==1,one[tt],leaf]]]];
      ask=If[z>0,probe[z],If[i>1,op[bb,Join[mass[bb,i-2],{cc,bb}]],aa]];
      save=mk[two[tt],two[inst[ctrl,{tt}]]];
      ctrl=inst[ask,{leaf,save,tt,leaf,mk[ww,two[wr]]}],{i,Length[rows],1,-1}];
   ds=one[mk[ww,leaf]];rhs=mk[ds,one[mk[one[mk[tt,ctrl]],ds]]];
   rhs=Fold[mk[del[#2],mk[tt,one[#1]]]&,rhs,Reverse[lay["load",{},True,Null]]];
   root=mk[mk[one[inst[aa,{mk[tt,one[ctrl]]}]],mark[0]],mk[tt,rhs]];
   eight=mark[8]][[2,1]];
 <|"Edges"->heap,"Root"->root,"Nodes"->2 count[root]-1,"Hash"->{h1[root],h2[root]},
   "Fork"->eight,"Flag"->tag[leaf],"One"->tag[one[tt]]|>];

(* Exact reference on shared terms. The finite classifier distinguishes the
   literal flag, true tag and M8 even when applications have just been built. *)
alphabet=DeleteDuplicates[Join[{0},Cases[{literal[0],literal[1],
   {0,{{0,{{0,Nest[{0,#}&,{0,0},32]},0}},0}}},_List,{1,Infinity}]]];
identity[t_]:=First[FirstPosition[alphabet,t,{0},{1}]];
code0=identity[literal[0]];code1=identity[literal[1]];
code8=identity[{0,{{0,{{0,Nest[{0,#}&,{0,0},32]},0}},0}}];
matrix=Table[If[i==0||j==0,0,identity[{alphabet[[i]],alphabet[[j]]}]],
  {i,0,Length[alphabet]},{j,0,Length[alphabet]}];
StartS[seed_Association]:=Module[{a=seed["Edges"],root=seed["Root"],c,m,v={},i,j,l,r,b},
 If[!(1<=root<=Length[a])||First[a]=!={1,1},Return[$Failed]];
 c=ConstantArray[1,Length[a]];m=ConstantArray[1,Length[a]];
 Do[{l,r}=a[[j]];If[!(1<=l<j&&1<=r<j),Return[$Failed]];
    c[[j]]=c[[l]]+c[[r]];m[[j]]=matrix[[m[[l]]+1,m[[r]]+1]],{j,2,Length[a]}];
 i=root;While[i>1,AppendTo[v,a[[i,2]]];i=a[[i,1]]];
 b=Mod[c[[root]],2];
 <|"Edges"->a,"Count"->c,"Code"->m,"Stack"->v,"Index"->0,"Leaves"->c[[root]],
   "Reader"->TableS[[1,b+1,2]],"Coupled"->KeyExistsQ[seed,"ROM"],"Changes"->1,"Small"->1,"WordState"->1,"Growth"->0,"Pulse"->b,"Events"->{},"FirstOn"->-1,"FirstFlat"->-1|>];

validNote[a_,u_]:=Module[{h=a[[a[[a[[u,2]],2]],1]]},
 h!=1&&a[[h,1]]==1&&a[[h,2]]!=1];
ObserveS[z_Association]:=Module[{a=z["Edges"],s=z["Stack"],m=z["Code"],on,word,t},
 on=Length[s]>=3&&MemberQ[m[[Drop[s,-2]]],code0];
 word=Flatten[Reap[Do[t=m[[a[[u,1]]]];
    If[(t==code0||t==code1)&&validNote[a,u],Sow[Boole[t==code1]]],{u,s}]][[2]]];
 <|"Index"->z["Index"],"Leaves"->z["Leaves"],"On"->on,"Word"->word,
   "Flat"->(Length[s]>=3&&s[[-3]]==1),"Pulse"->z["Pulse"]|>];

AdvanceS[z_Association,bound_Integer]/;0<=bound<=8192:=Catch[Module[
 {a,c,m,st,nn=Length[z["Edges"]],n=Length[z["Stack"]],k=z["Index"],mass=z["Leaves"],
  state=z["Reader"],pulse=z["Pulse"],events=z["Events"],on=z["FirstOn"],flat=z["FirstFlat"],
  i,j,f,g,x,b,o,flags=0,inc,state2=z["Changes"],o2,state3=z["Small"],o3,state4=z["WordState"],o4,growth=z["Growth"]},
 a=Join[z["Edges"],ConstantArray[{1,1},bound]];
 c=Join[z["Count"],ConstantArray[1,bound]];m=Join[z["Code"],ConstantArray[0,bound]];
 st=Join[z["Stack"],ConstantArray[1,nn+2 bound+8]];
 Do[If[m[[st[[j]]]]==code0,flags++],{j,n}];
 For[i=0,i<=bound,i++,
   If[n<3,If[i==bound,Break[],Throw[$Failed]]];
   f=st[[n]];g=st[[n-1]];x=st[[n-2]];
   If[m[[f]]==code0,flags--];If[m[[g]]==code0,flags--];
   If[flags>0&&on<0,on=k];If[TrueQ[z["Coupled"]]&&on>=0&&flags==0,Throw[$Failed]];
   If[x==1&&flat<0,flat=k];
   If[i==bound,Break[]];
   nn++;a[[nn]]={g,x};c[[nn]]=c[[g]]+c[[x]];
   m[[nn]]=matrix[[m[[g]]+1,m[[x]]+1]];
   st[[n-2]]=nn;st[[n-1]]=x;n--;
   If[m[[nn]]==code0,flags++];
   While[f>1,If[n>=Length[st],Throw[$Failed]];n++;j=a[[f,2]];st[[n]]=j;
     If[m[[j]]==code0,flags++];f=a[[f,1]]];
   inc=Mod[c[[x]]-1,2];{o2,state2}=ChangesTableS[[state2,inc+1]];
   {o3,state3}=SmallTableS[[state3,inc+1]];
   {o4,state4}=WordTableS[[state4,inc+1]];growth=Mod[65537 growth+inc,2147483647];
   mass+=c[[x]]-1;k++;b=Mod[mass,2];pulse=Mod[65537 pulse+b,2147483647];
   {o,state}=TableS[[state,b+1]];
   If[z["Coupled"]&&(o=!=o2||o=!=o3||o4=!=If[o===3,0,o]),Throw[$Failed]];
   If[o>0,AppendTo[events,{k,o}]]];
 <|"Edges"->a,"Count"->c,"Code"->m,"Stack"->Take[st,n],"Index"->k,"Leaves"->mass,
   "Reader"->state,"Coupled"->z["Coupled"],"Changes"->state2,"Small"->state3,"WordState"->state4,"Growth"->growth,"Pulse"->pulse,"Events"->events,"FirstOn"->on,"FirstFlat"->flat|>]];

ForkS[z_Association]:=Module[{a=z["Edges"],s=z["Stack"],m=z["Code"],u,x,l,r},
 If[Length[s]<4,Return[$Failed]];
 {u,x,r,l}=Take[s,-4];
 If[m[[a[[u,1]]]]=!=code8||!validNote[a,u]||a[[u,2]]=!=x,Return[$Failed]];
 (* Before the split the suffix contains M8 X. One head step creates the two
    children. Both use the same X. Each child may now evolve independently. *)
 Map[Function[w,StartS[<|"Edges"->Append[a,{w,x}],"Root"->Length[a]+1|>]],{l,r}]];
(* Inert checkpoints. The receipt must be kept independently of the payload.
   Never evaluate text supplied by a checkpoint. Preserve integers as decimal
   strings when they can exceed the exact range of a numeric JSON consumer. *)
bindings[]:={FileHash[FileNameJoin[{dir,"Fixed50.wl"}],"SHA256","HexString"]};
SaveRelayS[z_Association,name_String,id_String]:=Module[{record,st,saved},
 If[FileExistsQ[name]||Length[z["Edges"]]>2000000||!TrueQ[z["Coupled"]],Return[$Failed]];
 st=Join[z,<|"Leaves"->IntegerString[z["Leaves"]],"Count"->(IntegerString/@z["Count"])|>];
 record=<|"Format"->1,"Case"->id,"Inputs"->bindings[],"State"->st|>;
 saved=Export[name,record,"RawJSON"];
 If[saved===$Failed,Return[$Failed]];
 {id,z["Index"],FileHash[name,"SHA256","HexString"]}];
LoadRelayS[name_String,{id_String,k_Integer,sha_String}]:=Module[{r,z,a,st,nn,n,c,m,l,b,i},
 If[!FileExistsQ[name]||FileByteCount[name]>512000000||
    FileHash[name,"SHA256","HexString"]=!=sha,Return[$Failed]];
 r=Import[name,"RawJSON"];
 If[!AssociationQ[r]||r["Format"]=!=1||r["Case"]=!=id||r["Inputs"]=!=bindings[],Return[$Failed]];
 z=r["State"];
 If[!AssociationQ[z]||z["Index"]=!=k||k<0||!TrueQ[z["Coupled"]],Return[$Failed]];
 a=z["Edges"];st=z["Stack"];nn=Length[a];
 If[!(1<=nn<=2000000)||!MatrixQ[a,IntegerQ]||Dimensions[a]=!={nn,2}||First[a]=!={1,1}||
    !VectorQ[st,IntegerQ]||!AllTrue[st,1<=#<=nn&],Return[$Failed]];
 c=ConstantArray[1,nn];m=ConstantArray[1,nn];
 Do[{l,b}=a[[i]];If[!(1<=l<i&&1<=b<i),Return[$Failed]];
    c[[i]]=c[[l]]+c[[b]];m[[i]]=matrix[[m[[l]]+1,m[[b]]+1]],{i,2,nn}];
 n=1+Total[c[[st]]];
 If[z["Count"]=!=(IntegerString/@c)||z["Leaves"]=!=IntegerString[n]||z["Code"]=!=m||
    !IntegerQ[z["Reader"]]||!(1<=z["Reader"]<=Length[TableS])||
    !IntegerQ[z["WordState"]]||!(1<=z["WordState"]<=Length[WordTableS])||
    !IntegerQ[z["Small"]]||!(1<=z["Small"]<=Length[SmallTableS])||
    !IntegerQ[z["Changes"]]||!(1<=z["Changes"]<=Length[ChangesTableS]),Return[$Failed]];
 Join[z,<|"Count"->c,"Leaves"->n|>]];

UniversalTable[]:=rows;
EncodeProgram[m_List,p_Integer:0]:=SerializeS[m,p];
CompileFixed[m_List,z_?bitsQ]:=SeedS[m,0,z];
TwinTable[m_List]:=Map[Function[e,{e,e}],m,{2}];
EncodeInput[x_?bitsQ]:=FrameS[x];
cell[b_]:=Join[{0,1,1,b},ConstantArray[0,9]];
LiteralBits[x_?bitsQ]:=Join[{1,1,0,1},ConstantArray[0,9],cell[1],Flatten[cell/@x]];
StripBits[x_?bitsQ]:=Table[x[[30+13 j]],{j,0,Quotient[Max[0,Length[x]-26],13]-1}];
HeadStep[a_Association]:=AdvanceS[a,1];
HeadStep[t_]:=HeadS[t];
StructuralSignal[a_Association]:=ObserveS[a]["On"];
StructuralSignal[t_]:=SignalS[t];
StructuralOutput[a_Association]:=With[{o=ObserveS[a]},If[TrueQ[o["On"]],o["Word"],Missing["Pending"]]];
StructuralOutput[t_]:=If[TrueQ[SignalS[t]],ReadS[t],Missing["Pending"]];
GrowthParity[a_Association]:=With[{v=a["Stack"]},If[Length[v]<3,None,Mod[a["Count"][[v[[-3]]]]-1,2]]];
GrowthParity[t_]:=With[{v=spine[t]},If[Length[v]<3,None,Mod[LeavesS[v[[-3]]]-1,2]]];
TemporalOutput[bits_?bitsQ]:=Module[{q=1,z,y={}},
 Do[{z,q}=SmallTableS[[q,b+1]];If[z==3,Break[]];If[z>0,AppendTo[y,z-1]],{b,bits}];
 If[z===3,y,Missing["Pending"]]];
CollectS[z_Association]:=Module[{a=z["Edges"],stack=z["Stack"],live,id,ids,e,j},
 live=ConstantArray[0,Length[a]];live[[1]]=1;
 Do[live[[j]]=1,{j,stack}];
 Do[If[live[[j]]==1,live[[a[[j,1]]]]=1;live[[a[[j,2]]]]=1],{j,Length[a],2,-1}];
 id=Accumulate[live];ids=Flatten[Position[live,1,{1}]];
 e=Map[Function[v,id[[v]]],a[[ids]]];
 Join[z,<|"Edges"->e,"Stack"->id[[stack]],"Count"->z["Count"][[ids]],"Code"->z["Code"][[ids]]|>]];
RunShared[z_Association,n_Integer]/;n>=0:=Module[{a=z,k=n,j,at=0},
 While[k>0,j=Min[8192,k];a=AdvanceS[a,j];If[a===$Failed,Return[$Failed]];
 k-=j;at+=j;If[at>=131072,a=CollectS[a];at=0]];a];
(* Direct nine-state recognizer, independent of the marker classifier. *)
delta9[0,j_]:=Switch[j,0,1,2,3,4,5,_,6];
delta9[8,_]=8;
delta9[1,0]=2;delta9[3,0]=4;
delta9[i_,j_]:=If[j==5&&MemberQ[{2,4,7},i],8,7];
state9[0]=0;
state9[{l_,r_}]:=delta9[state9[l],state9[r]];
Accept9[t_]:=state9[t]===8;
Accept9[z_Association]:=Module[{a=z["Edges"],v,l,r},
 v=ConstantArray[0,Length[a]];
 Do[{l,r}=a[[j]];v[[j]]=delta9[v[[l]],v[[r]]],{j,2,Length[a]}];
 If[KeyExistsQ[z,"Stack"],Fold[delta9,0,Reverse[v[[z["Stack"]]]]],v[[z["Root"]]]]===8];

ShapeS[z_Association]/;KeyExistsQ[z,"Root"]:=Module[{a=z["Edges"],h,c,l,r,t=z["Root"]},
 c=ConstantArray[1,Length[a]];h=ConstantArray[0,Length[a]];
 Do[{l,r}=a[[j]];c[[j]]=c[[l]]+c[[r]];h[[j]]=Max[h[[l]],h[[r]]]+1,{j,2,Length[a]}];
 {2 c[[t]]-1,c[[t]],h[[t]]}];

(* A halt is separate from the most recent emission. A validated value
   ignores any additional input. A complete stream can be split anywhere. *)
StageS[]:={1,{},False};
StageS[{q_,v_List,False},b:(0|1)]:=With[{e=SmallTableS[[q,1+b]]},
 {Last[e],If[MemberQ[{1,2},First[e]],Append[v,First[e]-1],v],First[e]===3}];
StageS[u:{_,_List,True},0|1]:=u;
(* The transducer has exactly two state coordinates. No output word,
   generation index, program or stack is passed into its transitions. *)
LetterS[]:={1,0};
LetterS[{q_Integer,r_Integer},b:(0|1)]/;1<=q<=106&&0<=r<39:=
 Module[{c,t},
  {c,t}=SmallTableS[[q,1+b]];
  Switch[c,
   0,{{t,r},0},
   3,{{t,r},3},
   _,{{t,If[r===38,26,r+1]},If[r===29,c,0]}]];
ParityResult[a_?bitsQ]:=Module[{s=LetterS[],c=0,d},
 d=Last[Reap[Do[{s,c}=LetterS[s,b];If[c===3,Break[]];If[c>0,Sow[c-1]],{b,a}]]];
 If[c===3,Flatten[d],Missing["Pending"]]];
LiteralResult[t_]:=With[{w=StructuralOutput[t]},If[MissingQ[w],w,StripBits[w]]];

(* Total complete-cell adapter on finite tapes. Numeric codes 0..29
   wait for the data position, 30..38 retain 0, 39..47 retain 1.
   The second component is a list of zero or one output bits. *)
Cell48[]:=29;
Cell48[q_Integer,b:(0|1)]/;0<=q<48:=Which[
  q==0,{38+9 b,{}},
  q==30||q==39,{3,{Quotient[q-30,9]}},
  True,{q-1,{}}];
(* Optional total adapter after the same 106-state reader.
   A raw 0 is silent. Raw codes 1 and 2 give a tape bit. A raw 3
   validates without flushing a partial cell or waiting for more bits. *)
CellLetterS[]:={1,Cell48[]};
CellLetterS[{q_Integer,r_Integer},b:(0|1)]/;1<=q<=106&&0<=r<48:=
 Module[{c,t,u,v},
  {c,t}=SmallTableS[[q,1+b]];
  If[c===0||c===3,Return[{{t,r},c}]];
  {u,v}=Cell48[r,c-1];
  {{t,u},If[v==={},0,1+First[v]]}];
CompleteParityResult[a_?bitsQ]:=Module[{s=CellLetterS[],c=0,d},
 d=Last[Reap[Do[{s,c}=CellLetterS[s,b];If[c===3,Break[]];If[c>0,Sow[c-1]],{b,a}]]];
 If[c===3,Flatten[d],Missing["Pending"]]];
FusedRead[t:(0|{_,_})]:=Module[{x=t,q=Cell48[],v,a},
 If[!Accept9[t],Return[Missing["Pending"]]];
 Flatten[Last[Reap[While[x=!=0,
   a=note[Last[x]];
   If[a=!={},{q,v}=Cell48[q,First[a]];If[v=!={},Sow[First[v]]]];
   x=First[x]]]]]];
FusedRead[z_Association]/;KeyExistsQ[z,"Stack"]:=Module[
 {a=z["Edges"],m=z["Code"],q=Cell48[],v,t},
 If[!Accept9[z],Return[Missing["Pending"]]];
 Flatten[Last[Reap[Do[
   t=m[[a[[u,1]]]];
   If[(t==code0||t==code1)&&validNote[a,u],
     {q,v}=Cell48[q,Boole[t==code1]];If[v=!={},Sow[First[v]]]],
   {u,z["Stack"]}]]]]];

(* Parallel reduction is indexed by occurrences. Both implementations
   reject repeated positions and prefix overlaps, even in a DAG. *)
locationsQ[paths_]:=ListQ[paths]&&AllTrue[paths,
 Function[p,ListQ[p]&&AllTrue[p,MemberQ[{1,2},#]&]]];
childrenAt[paths_,side_]:=Rest/@Select[paths,First[#]===side&];
batch[t_,paths_]:=Which[
 paths==={},t,
 paths==={{}},With[{v=redex[t]},If[v===None,Throw[$Failed],v]],
 MemberQ[paths,{}]||t===0,Throw[$Failed],
 True,{batch[First[t],childrenAt[paths,1]],batch[Last[t],childrenAt[paths,2]]}];
BatchS[t_,paths_List]:=If[locationsQ[paths],Catch[batch[t,paths]],$Failed];

(* Exact conversions for differential checks. No external program or
   acceptance metadata is inherited after an arbitrary occurrence edit. *)
PackLiteralS[t_]:=Catch[Module[{a={{1,1}},visit,mk,j},
 mk[l_Integer,r_Integer]:=mk[l,r]=(AppendTo[a,{l,r}];Length[a]);
 visit[0]=1;
 visit[{l_,r_}]:=mk[visit[l],visit[r]];
 visit[_]:=Throw[$Failed];
 j=visit[t];<|"Edges"->a,"Root"->j|>]];
asRoot[z_Association]:=Module[{a=z["Edges"],t=1},
 If[KeyExistsQ[z,"Stack"],
   Do[AppendTo[a,{t,j}];t=Length[a],{j,Reverse[z["Stack"]]}],
   t=z["Root"]];
 <|"Edges"->a,"Root"->t|>];
(* The cap concerns the number of leaves, tested before expansion.
   Stop the size computation at cap+1 for all inaccessible vertices too. *)
UnpackLiteralS[z_Association,cap_Integer:128]/;1<=cap<=128:=Catch[Module[
 {r,a,t,v,l,b,visit},
 r=asRoot[z];a=r["Edges"];t=r["Root"];
 If[!IntegerQ[t]||!(1<=t<=Length[a])||First[a]=!={1,1},Throw[$Failed]];
 v=ConstantArray[1,t];
 Do[{l,b}=a[[j]];
   If[!IntegerQ[l]||!IntegerQ[b]||!(1<=l<j&&1<=b<j),Throw[$Failed]];
   v[[j]]=Min[cap+1,v[[l]]+v[[b]]],{j,2,t}];
 If[v[[t]]>cap,Throw[$Failed]];
 visit[1]=0;
 visit[j_Integer]:=visit/@a[[j]];
 visit[t]]];

(* Copy only touched application paths. The old array is a fixed prefix
   of the result. The third argument appears twice and is never edited. *)
BatchSharedS[z_Association,paths_List]:=Catch[Module[{root,a,mk,visit,u},
 If[!locationsQ[paths],Throw[$Failed]];
 root=asRoot[z];a=root["Edges"];
 mk[l_Integer,r_Integer]:=(AppendTo[a,{l,r}];Length[a]);
 visit[j_Integer,ps_List]:=Module[{l,r,h,f,g},
   If[ps==={},Return[j]];
   If[j==1,Throw[$Failed]];
   {l,r}=a[[j]];
   If[ps==={{}},
     h=a[[l,1]];
     If[l==1||h==1||a[[h,1]]!=1,Throw[$Failed]];
     f=a[[h,2]];g=a[[l,2]];
     Return[mk[mk[f,r],mk[g,r]]]];
   If[MemberQ[ps,{}],Throw[$Failed]];
   mk[visit[l,childrenAt[ps,1]],visit[r,childrenAt[ps,2]]]];
 u=visit[root["Root"],paths];<|"Edges"->a,"Root"->u|>]];
End[];
EndPackage[];
