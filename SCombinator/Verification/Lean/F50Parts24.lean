import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item24.rates : List Nat :=
  [3090,2936,2924,2918,2926,0,27,31,39,43,47,51,63,67,71,79,83,87,91,95,111,115,119,127,131,135,139,151,155,159,167,171,175,179,183,187,3067,3063,621,625,631,635,643,647,653,657,667,671,677,0,689,693,0,703,0]

theorem Item24.write : writeCheck 24 3065 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item24.ports : portsCheck 24 Item24.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item24.low : ten (ask 24 Item24.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item24.second : ten (ask 24 Item24.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item24.third : ten (ask 24 Item24.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item24.fourth : ten (ask 24 Item24.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item24.high : ten (ask 24 Item24.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item24.paid : Fixed50.Grid.Paid 24 :=
  Parts.join 24 3065 Item24.rates Item24.write Item24.ports
    (Parts.assemble Item24.low Item24.second Item24.third Item24.fourth Item24.high)

#print axioms Fixed50.Parts.Item24.write
#print axioms Fixed50.Parts.Item24.ports
#print axioms Fixed50.Parts.Item24.low
#print axioms Fixed50.Parts.Item24.second
#print axioms Fixed50.Parts.Item24.third
#print axioms Fixed50.Parts.Item24.fourth
#print axioms Fixed50.Parts.Item24.high
#print axioms Fixed50.Parts.Item24.paid
end Fixed50.Parts
