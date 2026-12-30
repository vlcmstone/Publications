import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 28, tag 36, side 0
theorem paid28 : Paid 28 :=
  redeem 28 3121 [3177,2982,2980,2974,2982,0,21,25,33,37,41,51,55,59,67,71,75,87,91,95,103,107,111,121,125,129,137,141,145,3117,382,3107,603,607,613,617,621,631,635,641,645,649,653,667,671,677,681,685,695,0,705,709,0,717,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid28
end Fixed50.Grid
