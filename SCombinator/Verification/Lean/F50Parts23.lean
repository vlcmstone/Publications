import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item23.rates : List Nat :=
  [3114,2960,2948,2942,2950,0,25,29,37,41,45,49,61,65,69,77,81,85,89,103,107,111,119,123,127,131,143,147,151,159,163,167,171,175,3091,3087,635,639,645,649,657,661,667,671,675,687,691,697,701,0,713,719,0,727,0]

theorem Item23.write : writeCheck 23 3089 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item23.ports : portsCheck 23 Item23.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item23.low : ten (ask 23 Item23.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item23.second : ten (ask 23 Item23.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item23.third : ten (ask 23 Item23.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item23.fourth : ten (ask 23 Item23.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item23.high : ten (ask 23 Item23.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item23.paid : Fixed50.Grid.Paid 23 :=
  Parts.join 23 3089 Item23.rates Item23.write Item23.ports
    (Parts.assemble Item23.low Item23.second Item23.third Item23.fourth Item23.high)

#print axioms Fixed50.Parts.Item23.write
#print axioms Fixed50.Parts.Item23.ports
#print axioms Fixed50.Parts.Item23.low
#print axioms Fixed50.Parts.Item23.second
#print axioms Fixed50.Parts.Item23.third
#print axioms Fixed50.Parts.Item23.fourth
#print axioms Fixed50.Parts.Item23.high
#print axioms Fixed50.Parts.Item23.paid
end Fixed50.Parts
