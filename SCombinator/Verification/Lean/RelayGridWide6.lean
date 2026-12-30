import RelayGrid

namespace Relay.Grid.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 22, tag 33
theorem line22 : Paid .relay 22 :=
  redeem .relay 22 [3088,2890,2888,2882,2890,0,23,27,35,39,43,53,57,61,69,73,77,81,95,99,103,111,115,119,129,133,137,145,149,153,157,3025,3021,617,621,627,631,639,643,649,653,657,669,673,679,683,0,695,701,0,709,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 23, tag 63
theorem line23 : Paid .relay 23 :=
  redeem .relay 23 [3064,2866,2864,2858,2866,0,23,27,35,39,43,47,59,63,67,75,79,83,87,101,105,109,117,121,125,129,141,145,149,157,161,165,169,3001,2997,603,607,613,617,625,629,635,639,649,653,659,0,671,675,0,685,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 24, tag 35
theorem line24 : Paid .relay 24 :=
  redeem .relay 24 [3090,2892,2890,2884,2892,0,21,27,31,35,45,49,55,59,63,75,79,85,89,93,103,107,113,117,121,3021,364,3011,587,591,595,603,607,611,621,625,629,637,641,645,657,661,665,673,677,681,0,695,699,0,711,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 25, tag 36
theorem line25 : Paid .relay 25 :=
  redeem .relay 25 [3078,2880,2878,2872,2880,0,23,29,33,37,47,51,57,61,65,77,81,87,91,95,105,109,115,119,123,127,3009,364,2999,585,589,595,599,603,613,617,623,627,631,635,649,653,659,663,667,677,0,687,691,0,699,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Wide.line22
#print axioms Relay.Grid.Wide.line23
#print axioms Relay.Grid.Wide.line24
#print axioms Relay.Grid.Wide.line25
end Relay.Grid.Wide
