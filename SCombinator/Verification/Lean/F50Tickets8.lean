import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 9, tag 14, side 0
theorem paid8 : Paid 8 :=
  redeem 8 3219 [3076,3058,3056,3231,3042,0,19,25,29,37,41,47,51,55,3191,3187,601,605,609,617,621,625,635,639,643,651,655,659,663,677,681,685,693,697,701,711,715,719,727,731,735,739,743,747,751,755,759,763,767,0,775,779,0,787,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid8
end Fixed50.Grid
