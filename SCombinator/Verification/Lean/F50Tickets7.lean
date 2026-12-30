import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 8, tag 13, side 0
theorem paid7 : Paid 7 :=
  redeem 7 3085 [2956,2948,2946,3090,2932,0,19,25,29,37,41,47,51,55,3071,3067,601,605,609,617,621,625,635,639,643,651,655,659,663,677,681,685,693,697,701,711,715,719,727,731,735,739,743,747,751,755,759,763,767,0,775,779,0,787,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid7
end Fixed50.Grid
