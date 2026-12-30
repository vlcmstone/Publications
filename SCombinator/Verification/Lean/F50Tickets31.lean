import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 31, tag 39, side 0
theorem paid31 : Paid 31 :=
  redeem 31 3685 [3682,3705,3508,3502,3510,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,111,115,121,125,133,137,143,147,157,161,167,171,179,183,189,193,197,3651,3657,3647,830,834,838,846,850,854,858,870,0,878,886,0,894,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid31
end Fixed50.Grid
