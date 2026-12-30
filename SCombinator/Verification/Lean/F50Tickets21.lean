import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 21, tag 30, side 0
theorem paid21 : Paid 21 :=
  redeem 21 2951 [3000,2838,2834,2826,2836,0,25,29,37,41,45,55,59,63,71,75,79,83,97,101,105,113,117,121,131,135,139,147,151,155,159,163,2977,2973,647,651,657,661,665,675,679,685,689,693,705,709,715,719,723,0,737,743,0,751,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid21
end Fixed50.Grid
