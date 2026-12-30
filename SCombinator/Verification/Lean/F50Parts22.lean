import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item22.rates : List Nat :=
  [2841,2648,2644,2636,2646,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,103,107,111,115,119,123,127,131,135,139,143,147,151,155,159,163,167,171,175,179,183,187,191,195,199,2777,2783,475,0,483,491,0,499,0]

theorem Item22.write : writeCheck 22 2857 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item22.ports : portsCheck 22 Item22.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item22.low : ten (ask 22 Item22.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item22.second : ten (ask 22 Item22.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item22.third : ten (ask 22 Item22.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item22.fourth : ten (ask 22 Item22.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item22.high : ten (ask 22 Item22.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item22.paid : Fixed50.Grid.Paid 22 :=
  Parts.join 22 2857 Item22.rates Item22.write Item22.ports
    (Parts.assemble Item22.low Item22.second Item22.third Item22.fourth Item22.high)

#print axioms Fixed50.Parts.Item22.write
#print axioms Fixed50.Parts.Item22.ports
#print axioms Fixed50.Parts.Item22.low
#print axioms Fixed50.Parts.Item22.second
#print axioms Fixed50.Parts.Item22.third
#print axioms Fixed50.Parts.Item22.fourth
#print axioms Fixed50.Parts.Item22.high
#print axioms Fixed50.Parts.Item22.paid
end Fixed50.Parts
