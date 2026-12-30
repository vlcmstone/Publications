import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item8.rates : List Nat :=
  [3076,3058,3056,3231,3042,0,19,25,29,37,41,47,51,55,3191,3187,601,605,609,617,621,625,635,639,643,651,655,659,663,677,681,685,693,697,701,711,715,719,727,731,735,739,743,747,751,755,759,763,767,0,775,779,0,787,0]

theorem Item8.write : writeCheck 8 3219 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item8.ports : portsCheck 8 Item8.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item8.low : ten (ask 8 Item8.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item8.second : ten (ask 8 Item8.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item8.third : ten (ask 8 Item8.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item8.fourth : ten (ask 8 Item8.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item8.high : ten (ask 8 Item8.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item8.paid : Fixed50.Grid.Paid 8 :=
  Parts.join 8 3219 Item8.rates Item8.write Item8.ports
    (Parts.assemble Item8.low Item8.second Item8.third Item8.fourth Item8.high)

#print axioms Fixed50.Parts.Item8.write
#print axioms Fixed50.Parts.Item8.ports
#print axioms Fixed50.Parts.Item8.low
#print axioms Fixed50.Parts.Item8.second
#print axioms Fixed50.Parts.Item8.third
#print axioms Fixed50.Parts.Item8.fourth
#print axioms Fixed50.Parts.Item8.high
#print axioms Fixed50.Parts.Item8.paid
end Fixed50.Parts
