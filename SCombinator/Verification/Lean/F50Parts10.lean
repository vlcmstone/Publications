import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item10.rates : List Nat :=
  [3252,3088,3086,3080,3088,0,21,25,33,37,41,51,55,59,67,71,75,79,3229,3225,729,733,739,743,751,755,761,765,769,781,785,791,795,803,807,813,817,821,825,829,833,837,841,845,849,853,857,861,865,0,873,877,0,885,0]

theorem Item10.write : writeCheck 10 3275 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item10.ports : portsCheck 10 Item10.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item10.low : ten (ask 10 Item10.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item10.second : ten (ask 10 Item10.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item10.third : ten (ask 10 Item10.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item10.fourth : ten (ask 10 Item10.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item10.high : ten (ask 10 Item10.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item10.paid : Fixed50.Grid.Paid 10 :=
  Parts.join 10 3275 Item10.rates Item10.write Item10.ports
    (Parts.assemble Item10.low Item10.second Item10.third Item10.fourth Item10.high)

#print axioms Fixed50.Parts.Item10.write
#print axioms Fixed50.Parts.Item10.ports
#print axioms Fixed50.Parts.Item10.low
#print axioms Fixed50.Parts.Item10.second
#print axioms Fixed50.Parts.Item10.third
#print axioms Fixed50.Parts.Item10.fourth
#print axioms Fixed50.Parts.Item10.high
#print axioms Fixed50.Parts.Item10.paid
end Fixed50.Parts
