import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 11, tag 20, side 0
theorem paid10 : Paid 10 :=
  redeem 10 3275 [3252,3088,3086,3080,3088,0,21,25,33,37,41,51,55,59,67,71,75,79,3229,3225,729,733,739,743,751,755,761,765,769,781,785,791,795,803,807,813,817,821,825,829,833,837,841,845,849,853,857,861,865,0,873,877,0,885,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid10
end Fixed50.Grid
