import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 27, tag 35, side 0
theorem paid27 : Paid 27 :=
  redeem 27 3071 [3096,2932,2930,2924,2932,0,25,31,35,39,49,53,59,63,67,71,85,89,95,99,103,113,117,123,127,131,135,139,3067,382,3057,605,609,613,621,625,629,639,643,647,655,659,663,675,679,683,691,695,699,0,713,717,0,729,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid27
end Fixed50.Grid
