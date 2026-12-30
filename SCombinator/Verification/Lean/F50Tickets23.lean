import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 23, tag 32, side 0
theorem paid23 : Paid 23 :=
  redeem 23 3089 [3114,2960,2948,2942,2950,0,25,29,37,41,45,49,61,65,69,77,81,85,89,103,107,111,119,123,127,131,143,147,151,159,163,167,171,175,3091,3087,635,639,645,649,657,661,667,671,675,687,691,697,701,0,713,719,0,727,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid23
end Fixed50.Grid
