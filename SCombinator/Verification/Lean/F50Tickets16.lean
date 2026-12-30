import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 17, tag 18, side 0
theorem paid16 : Paid 16 :=
  redeem 16 2588 [2507,2507,2503,2495,2495,0,23,29,33,37,47,51,57,61,65,77,81,87,91,95,105,109,115,119,123,127,2626,2622,623,627,631,639,643,647,657,661,665,673,677,681,685,699,703,707,715,719,723,733,737,0,749,753,0,761,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid16
end Fixed50.Grid
