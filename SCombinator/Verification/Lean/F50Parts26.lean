import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item26.rates : List Nat :=
  [3070,2906,2904,2898,2906,0,27,31,39,43,47,51,63,67,71,79,83,87,91,95,111,115,119,127,131,135,139,151,155,159,167,171,175,179,183,187,3047,3043,621,625,631,635,643,647,653,657,667,671,677,0,689,693,0,703,0]

theorem Item26.write : writeCheck 26 3025 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item26.ports : portsCheck 26 Item26.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item26.low : ten (ask 26 Item26.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item26.second : ten (ask 26 Item26.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item26.third : ten (ask 26 Item26.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item26.fourth : ten (ask 26 Item26.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item26.high : ten (ask 26 Item26.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item26.paid : Fixed50.Grid.Paid 26 :=
  Parts.join 26 3025 Item26.rates Item26.write Item26.ports
    (Parts.assemble Item26.low Item26.second Item26.third Item26.fourth Item26.high)

#print axioms Fixed50.Parts.Item26.write
#print axioms Fixed50.Parts.Item26.ports
#print axioms Fixed50.Parts.Item26.low
#print axioms Fixed50.Parts.Item26.second
#print axioms Fixed50.Parts.Item26.third
#print axioms Fixed50.Parts.Item26.fourth
#print axioms Fixed50.Parts.Item26.high
#print axioms Fixed50.Parts.Item26.paid
end Fixed50.Parts
