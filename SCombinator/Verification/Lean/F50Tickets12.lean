import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 13, tag 28, side 0
theorem paid12 : Paid 12 :=
  redeem 12 3307 [3268,3104,3102,3096,3104,0,21,27,31,35,45,49,55,59,63,67,3245,3241,739,743,749,753,761,765,771,775,785,789,795,799,807,811,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,0,889,893,0,901,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid12
end Fixed50.Grid
