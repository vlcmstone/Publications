import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item13.rates : List Nat :=
  [3361,3166,3164,3158,3166,0,21,27,31,35,45,49,55,59,63,67,3307,3303,739,743,749,753,761,765,771,775,785,789,795,799,807,811,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,0,889,893,0,901,0]

theorem Item13.write : writeCheck 13 3369 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item13.ports : portsCheck 13 Item13.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item13.low : ten (ask 13 Item13.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item13.second : ten (ask 13 Item13.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item13.third : ten (ask 13 Item13.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item13.fourth : ten (ask 13 Item13.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item13.high : ten (ask 13 Item13.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item13.paid : Fixed50.Grid.Paid 13 :=
  Parts.join 13 3369 Item13.rates Item13.write Item13.ports
    (Parts.assemble Item13.low Item13.second Item13.third Item13.fourth Item13.high)

#print axioms Fixed50.Parts.Item13.write
#print axioms Fixed50.Parts.Item13.ports
#print axioms Fixed50.Parts.Item13.low
#print axioms Fixed50.Parts.Item13.second
#print axioms Fixed50.Parts.Item13.third
#print axioms Fixed50.Parts.Item13.fourth
#print axioms Fixed50.Parts.Item13.high
#print axioms Fixed50.Parts.Item13.paid
end Fixed50.Parts
