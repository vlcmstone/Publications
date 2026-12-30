import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item9.rates : List Nat :=
  [2711,2699,2695,2687,2687,0,21,27,31,35,45,49,55,59,63,67,2828,2824,739,743,749,753,761,765,771,775,785,789,795,799,807,811,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,0,889,893,0,901,0]

theorem Item9.write : writeCheck 9 2896 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item9.ports : portsCheck 9 Item9.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item9.low : ten (ask 9 Item9.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item9.second : ten (ask 9 Item9.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item9.third : ten (ask 9 Item9.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item9.fourth : ten (ask 9 Item9.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item9.high : ten (ask 9 Item9.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item9.paid : Fixed50.Grid.Paid 9 :=
  Parts.join 9 2896 Item9.rates Item9.write Item9.ports
    (Parts.assemble Item9.low Item9.second Item9.third Item9.fourth Item9.high)

#print axioms Fixed50.Parts.Item9.write
#print axioms Fixed50.Parts.Item9.ports
#print axioms Fixed50.Parts.Item9.low
#print axioms Fixed50.Parts.Item9.second
#print axioms Fixed50.Parts.Item9.third
#print axioms Fixed50.Parts.Item9.fourth
#print axioms Fixed50.Parts.Item9.high
#print axioms Fixed50.Parts.Item9.paid
end Fixed50.Parts
