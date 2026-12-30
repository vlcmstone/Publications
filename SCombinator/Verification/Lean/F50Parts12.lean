import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item12.rates : List Nat :=
  [3268,3104,3102,3096,3104,0,21,27,31,35,45,49,55,59,63,67,3245,3241,739,743,749,753,761,765,771,775,785,789,795,799,807,811,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,0,889,893,0,901,0]

theorem Item12.write : writeCheck 12 3307 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item12.ports : portsCheck 12 Item12.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item12.low : ten (ask 12 Item12.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item12.second : ten (ask 12 Item12.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item12.third : ten (ask 12 Item12.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item12.fourth : ten (ask 12 Item12.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item12.high : ten (ask 12 Item12.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item12.paid : Fixed50.Grid.Paid 12 :=
  Parts.join 12 3307 Item12.rates Item12.write Item12.ports
    (Parts.assemble Item12.low Item12.second Item12.third Item12.fourth Item12.high)

#print axioms Fixed50.Parts.Item12.write
#print axioms Fixed50.Parts.Item12.ports
#print axioms Fixed50.Parts.Item12.low
#print axioms Fixed50.Parts.Item12.second
#print axioms Fixed50.Parts.Item12.third
#print axioms Fixed50.Parts.Item12.fourth
#print axioms Fixed50.Parts.Item12.high
#print axioms Fixed50.Parts.Item12.paid
end Fixed50.Parts
