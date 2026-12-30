import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 22, tag 33
theorem line22 : Paid .balanced 22 :=
  redeem .balanced 22 [2998,2830,2828,2822,2830,0,23,27,35,39,43,53,57,61,69,73,77,81,95,99,103,111,115,119,129,133,137,145,149,153,157,2965,2961,617,621,627,631,639,643,649,653,657,669,673,679,683,0,695,701,0,709,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 23, tag 63
theorem line23 : Paid .balanced 23 :=
  redeem .balanced 23 [2974,2806,2804,2798,2806,0,23,27,35,39,43,47,59,63,67,75,79,83,87,101,105,109,117,121,125,129,141,145,149,157,161,165,169,2941,2937,603,607,613,617,625,629,635,639,649,653,659,0,671,675,0,685,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 24, tag 35
theorem line24 : Paid .balanced 24 :=
  redeem .balanced 24 [3000,2832,2830,2824,2832,0,21,27,31,35,45,49,55,59,63,75,79,85,89,93,103,107,113,117,121,2961,364,2951,587,591,595,603,607,611,621,625,629,637,641,645,657,661,665,673,677,681,0,695,699,0,711,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 25, tag 36
theorem line25 : Paid .balanced 25 :=
  redeem .balanced 25 [3081,2882,2880,2874,2882,0,23,29,33,37,47,51,57,61,65,77,81,87,91,95,105,109,115,119,123,127,3011,364,3001,585,589,595,599,603,613,617,623,627,631,635,649,653,659,663,667,677,0,687,691,0,699,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Short.line22
#print axioms Relay.Grid.Short.line23
#print axioms Relay.Grid.Short.line24
#print axioms Relay.Grid.Short.line25
end Relay.Grid.Short
