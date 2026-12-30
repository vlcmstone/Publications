import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 41, tag 53, side 0
theorem paid41 : Paid 41 :=
  redeem 41 2206 [2153,2151,2149,2143,2141,0,25,29,37,41,45,55,59,63,71,75,79,91,95,99,107,111,115,125,129,133,141,145,149,153,169,173,177,185,189,193,203,207,211,219,223,227,239,243,247,255,259,263,273,0,281,289,0,297,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid41
end Fixed50.Grid
