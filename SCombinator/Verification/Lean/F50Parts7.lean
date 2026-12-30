import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item7.rates : List Nat :=
  [2956,2948,2946,3090,2932,0,19,25,29,37,41,47,51,55,3071,3067,601,605,609,617,621,625,635,639,643,651,655,659,663,677,681,685,693,697,701,711,715,719,727,731,735,739,743,747,751,755,759,763,767,0,775,779,0,787,0]

theorem Item7.write : writeCheck 7 3085 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item7.ports : portsCheck 7 Item7.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item7.low : ten (ask 7 Item7.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item7.second : ten (ask 7 Item7.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item7.third : ten (ask 7 Item7.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item7.fourth : ten (ask 7 Item7.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item7.high : ten (ask 7 Item7.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item7.paid : Fixed50.Grid.Paid 7 :=
  Parts.join 7 3085 Item7.rates Item7.write Item7.ports
    (Parts.assemble Item7.low Item7.second Item7.third Item7.fourth Item7.high)

#print axioms Fixed50.Parts.Item7.write
#print axioms Fixed50.Parts.Item7.ports
#print axioms Fixed50.Parts.Item7.low
#print axioms Fixed50.Parts.Item7.second
#print axioms Fixed50.Parts.Item7.third
#print axioms Fixed50.Parts.Item7.fourth
#print axioms Fixed50.Parts.Item7.high
#print axioms Fixed50.Parts.Item7.paid
end Fixed50.Parts
