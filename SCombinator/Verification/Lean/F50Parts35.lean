import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item35.rates : List Nat :=
  [3412,3550,3382,3374,3358,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3529,3525,769,773,777,785,789,793,0,807,811,0,823,0]

theorem Item35.write : writeCheck 35 3521 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item35.ports : portsCheck 35 Item35.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item35.low : ten (ask 35 Item35.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item35.second : ten (ask 35 Item35.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item35.third : ten (ask 35 Item35.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item35.fourth : ten (ask 35 Item35.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item35.high : ten (ask 35 Item35.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item35.paid : Fixed50.Grid.Paid 35 :=
  Parts.join 35 3521 Item35.rates Item35.write Item35.ports
    (Parts.assemble Item35.low Item35.second Item35.third Item35.fourth Item35.high)

#print axioms Fixed50.Parts.Item35.write
#print axioms Fixed50.Parts.Item35.ports
#print axioms Fixed50.Parts.Item35.low
#print axioms Fixed50.Parts.Item35.second
#print axioms Fixed50.Parts.Item35.third
#print axioms Fixed50.Parts.Item35.fourth
#print axioms Fixed50.Parts.Item35.high
#print axioms Fixed50.Parts.Item35.paid
end Fixed50.Parts
