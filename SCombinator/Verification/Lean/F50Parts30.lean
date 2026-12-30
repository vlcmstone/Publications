import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item30.rates : List Nat :=
  [3880,3683,3819,3653,3653,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3824,3820,769,773,777,785,789,793,0,807,811,0,823,0]

theorem Item30.write : writeCheck 30 3820 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item30.ports : portsCheck 30 Item30.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item30.low : ten (ask 30 Item30.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item30.second : ten (ask 30 Item30.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item30.third : ten (ask 30 Item30.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item30.fourth : ten (ask 30 Item30.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item30.high : ten (ask 30 Item30.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item30.paid : Fixed50.Grid.Paid 30 :=
  Parts.join 30 3820 Item30.rates Item30.write Item30.ports
    (Parts.assemble Item30.low Item30.second Item30.third Item30.fourth Item30.high)

#print axioms Fixed50.Parts.Item30.write
#print axioms Fixed50.Parts.Item30.ports
#print axioms Fixed50.Parts.Item30.low
#print axioms Fixed50.Parts.Item30.second
#print axioms Fixed50.Parts.Item30.third
#print axioms Fixed50.Parts.Item30.fourth
#print axioms Fixed50.Parts.Item30.high
#print axioms Fixed50.Parts.Item30.paid
end Fixed50.Parts
