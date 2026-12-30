import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 34, tag 46
theorem line34 : Paid .balanced 34 :=
  redeem .balanced 34 [3502,3301,3301,3301,3299,0,3611,3617,551,555,559,563,567,571,575,579,583,587,591,595,599,603,607,611,615,619,623,627,631,635,639,643,647,651,655,659,663,667,671,675,679,683,3607,772,776,782,0,794,798,0,808,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 35, tag 47
theorem line35 : Paid .balanced 35 :=
  redeem .balanced 35 [3687,3527,3513,3645,3491,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3656,3652,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 36, tag 48
theorem line36 : Paid .balanced 36 :=
  redeem .balanced 36 [3842,3651,3637,3800,3615,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3780,3776,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 37, tag 50
theorem line37 : Paid .balanced 37 :=
  redeem .balanced 37 [2503,2497,2495,2489,2487,0,23,27,35,39,43,47,59,63,67,75,79,83,87,91,2610,2608,585,589,595,599,603,613,617,623,627,631,643,647,653,657,661,671,675,681,685,689,693,697,701,705,0,713,717,0,725,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Short.line34
#print axioms Relay.Grid.Short.line35
#print axioms Relay.Grid.Short.line36
#print axioms Relay.Grid.Short.line37
end Relay.Grid.Short
