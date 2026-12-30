import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 30, tag 38, side 0
theorem paid30 : Paid 30 :=
  redeem 30 3820 [3880,3683,3819,3653,3653,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3824,3820,769,773,777,785,789,793,0,807,811,0,823,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid30
end Fixed50.Grid
