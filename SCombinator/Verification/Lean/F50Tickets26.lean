import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 26, tag 63, side 0
theorem paid26 : Paid 26 :=
  redeem 26 3025 [3070,2906,2904,2898,2906,0,27,31,39,43,47,51,63,67,71,79,83,87,91,95,111,115,119,127,131,135,139,151,155,159,167,171,175,179,183,187,3047,3043,621,625,631,635,643,647,653,657,667,671,677,0,689,693,0,703,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid26
end Fixed50.Grid
