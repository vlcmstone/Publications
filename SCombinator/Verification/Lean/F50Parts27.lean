import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item27.rates : List Nat :=
  [3096,2932,2930,2924,2932,0,25,31,35,39,49,53,59,63,67,71,85,89,95,99,103,113,117,123,127,131,135,139,3067,382,3057,605,609,613,621,625,629,639,643,647,655,659,663,675,679,683,691,695,699,0,713,717,0,729,0]

theorem Item27.write : writeCheck 27 3071 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item27.ports : portsCheck 27 Item27.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item27.low : ten (ask 27 Item27.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item27.second : ten (ask 27 Item27.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item27.third : ten (ask 27 Item27.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item27.fourth : ten (ask 27 Item27.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item27.high : ten (ask 27 Item27.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item27.paid : Fixed50.Grid.Paid 27 :=
  Parts.join 27 3071 Item27.rates Item27.write Item27.ports
    (Parts.assemble Item27.low Item27.second Item27.third Item27.fourth Item27.high)

#print axioms Fixed50.Parts.Item27.write
#print axioms Fixed50.Parts.Item27.ports
#print axioms Fixed50.Parts.Item27.low
#print axioms Fixed50.Parts.Item27.second
#print axioms Fixed50.Parts.Item27.third
#print axioms Fixed50.Parts.Item27.fourth
#print axioms Fixed50.Parts.Item27.high
#print axioms Fixed50.Parts.Item27.paid
end Fixed50.Parts
