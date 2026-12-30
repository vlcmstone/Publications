import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 40, tag 50, side 0
theorem paid40 : Paid 40 :=
  redeem 40 2730 [2605,2603,2601,2595,2593,0,21,27,31,39,43,49,53,57,69,73,79,83,91,95,101,105,109,2722,2720,607,611,617,621,625,635,639,645,649,653,657,671,675,681,685,689,699,703,709,713,717,721,725,729,0,737,741,0,749,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid40
end Fixed50.Grid
