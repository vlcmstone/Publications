import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item32.rates : List Nat :=
  [3942,3745,3912,3715,3715,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3886,3882,769,773,777,785,789,793,0,807,811,0,823,0]

theorem Item32.write : writeCheck 32 3882 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item32.ports : portsCheck 32 Item32.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item32.low : ten (ask 32 Item32.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item32.second : ten (ask 32 Item32.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item32.third : ten (ask 32 Item32.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item32.fourth : ten (ask 32 Item32.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item32.high : ten (ask 32 Item32.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item32.paid : Fixed50.Grid.Paid 32 :=
  Parts.join 32 3882 Item32.rates Item32.write Item32.ports
    (Parts.assemble Item32.low Item32.second Item32.third Item32.fourth Item32.high)

#print axioms Fixed50.Parts.Item32.write
#print axioms Fixed50.Parts.Item32.ports
#print axioms Fixed50.Parts.Item32.low
#print axioms Fixed50.Parts.Item32.second
#print axioms Fixed50.Parts.Item32.third
#print axioms Fixed50.Parts.Item32.fourth
#print axioms Fixed50.Parts.Item32.high
#print axioms Fixed50.Parts.Item32.paid
end Fixed50.Parts
