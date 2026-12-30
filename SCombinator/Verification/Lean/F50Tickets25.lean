import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 25, tag 33, side 0
theorem paid25 : Paid 25 :=
  redeem 25 3049 [3094,2930,2928,2922,2930,0,25,29,37,41,45,49,61,65,69,77,81,85,89,103,107,111,119,123,127,131,143,147,151,159,163,167,171,175,3071,3067,635,639,645,649,657,661,667,671,675,687,691,697,701,0,713,719,0,727,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid25
end Fixed50.Grid
