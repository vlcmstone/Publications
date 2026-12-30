import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 24, tag 62, side 0
theorem paid24 : Paid 24 :=
  redeem 24 3065 [3090,2936,2924,2918,2926,0,27,31,39,43,47,51,63,67,71,79,83,87,91,95,111,115,119,127,131,135,139,151,155,159,167,171,175,179,183,187,3067,3063,621,625,631,635,643,647,653,657,667,671,677,0,689,693,0,703,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid24
end Fixed50.Grid
