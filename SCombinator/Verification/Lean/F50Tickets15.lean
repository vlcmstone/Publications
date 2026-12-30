import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 16, tag 17, side 0
theorem paid15 : Paid 15 :=
  redeem 15 2596 [2497,2487,2483,2475,2475,0,19,25,29,37,41,47,51,61,65,71,75,83,87,93,97,2612,2608,559,563,567,575,579,583,587,599,603,607,615,619,623,627,641,645,649,657,661,665,669,681,685,689,697,701,0,709,713,0,721,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid15
end Fixed50.Grid
