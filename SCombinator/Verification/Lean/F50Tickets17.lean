import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 18, tag 6, side 0
theorem paid17 : Paid 17 :=
  redeem 17 2800 [2723,2715,2713,2857,2699,0,21,27,31,35,45,49,55,59,63,75,79,85,89,93,103,107,113,117,121,2836,410,414,418,426,430,434,444,448,452,460,464,468,480,484,488,496,500,504,514,518,522,530,534,0,542,546,0,554,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid17
end Fixed50.Grid
