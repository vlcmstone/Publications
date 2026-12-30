import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item34.rates : List Nat :=
  [3494,3663,3474,3456,3440,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3611,3607,769,773,777,785,789,793,0,807,811,0,823,0]

theorem Item34.write : writeCheck 34 3623 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item34.ports : portsCheck 34 Item34.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item34.low : ten (ask 34 Item34.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item34.second : ten (ask 34 Item34.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item34.third : ten (ask 34 Item34.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item34.fourth : ten (ask 34 Item34.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item34.high : ten (ask 34 Item34.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item34.paid : Fixed50.Grid.Paid 34 :=
  Parts.join 34 3623 Item34.rates Item34.write Item34.ports
    (Parts.assemble Item34.low Item34.second Item34.third Item34.fourth Item34.high)

#print axioms Fixed50.Parts.Item34.write
#print axioms Fixed50.Parts.Item34.ports
#print axioms Fixed50.Parts.Item34.low
#print axioms Fixed50.Parts.Item34.second
#print axioms Fixed50.Parts.Item34.third
#print axioms Fixed50.Parts.Item34.fourth
#print axioms Fixed50.Parts.Item34.high
#print axioms Fixed50.Parts.Item34.paid
end Fixed50.Parts
