import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 29, tag 37, side 0
theorem paid29 : Paid 29 :=
  redeem 29 3623 [3620,3612,3446,3440,3448,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,111,115,121,125,133,137,143,147,157,161,167,171,179,183,189,193,197,3589,3595,3585,830,834,838,846,850,854,858,870,0,878,886,0,894,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid29
end Fixed50.Grid
