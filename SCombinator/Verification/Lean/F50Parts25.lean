import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item25.rates : List Nat :=
  [3094,2930,2928,2922,2930,0,25,29,37,41,45,49,61,65,69,77,81,85,89,103,107,111,119,123,127,131,143,147,151,159,163,167,171,175,3071,3067,635,639,645,649,657,661,667,671,675,687,691,697,701,0,713,719,0,727,0]

theorem Item25.write : writeCheck 25 3049 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item25.ports : portsCheck 25 Item25.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item25.low : ten (ask 25 Item25.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item25.second : ten (ask 25 Item25.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item25.third : ten (ask 25 Item25.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item25.fourth : ten (ask 25 Item25.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item25.high : ten (ask 25 Item25.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item25.paid : Fixed50.Grid.Paid 25 :=
  Parts.join 25 3049 Item25.rates Item25.write Item25.ports
    (Parts.assemble Item25.low Item25.second Item25.third Item25.fourth Item25.high)

#print axioms Fixed50.Parts.Item25.write
#print axioms Fixed50.Parts.Item25.ports
#print axioms Fixed50.Parts.Item25.low
#print axioms Fixed50.Parts.Item25.second
#print axioms Fixed50.Parts.Item25.third
#print axioms Fixed50.Parts.Item25.fourth
#print axioms Fixed50.Parts.Item25.high
#print axioms Fixed50.Parts.Item25.paid
end Fixed50.Parts
