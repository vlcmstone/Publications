import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 14, tag 29, side 0
theorem paid13 : Paid 13 :=
  redeem 13 3369 [3361,3166,3164,3158,3166,0,21,27,31,35,45,49,55,59,63,67,3307,3303,739,743,749,753,761,765,771,775,785,789,795,799,807,811,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,0,889,893,0,901,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid13
end Fixed50.Grid
