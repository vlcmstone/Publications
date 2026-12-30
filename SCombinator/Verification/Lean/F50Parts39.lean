import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item39.rates : List Nat :=
  [3942,3745,3725,3898,3715,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3886,3882,769,773,777,785,789,793,0,807,811,0,823,0]

theorem Item39.write : writeCheck 39 3882 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item39.ports : portsCheck 39 Item39.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item39.low : ten (ask 39 Item39.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item39.second : ten (ask 39 Item39.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item39.third : ten (ask 39 Item39.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item39.fourth : ten (ask 39 Item39.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item39.high : ten (ask 39 Item39.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item39.paid : Fixed50.Grid.Paid 39 :=
  Parts.join 39 3882 Item39.rates Item39.write Item39.ports
    (Parts.assemble Item39.low Item39.second Item39.third Item39.fourth Item39.high)

#print axioms Fixed50.Parts.Item39.write
#print axioms Fixed50.Parts.Item39.ports
#print axioms Fixed50.Parts.Item39.low
#print axioms Fixed50.Parts.Item39.second
#print axioms Fixed50.Parts.Item39.third
#print axioms Fixed50.Parts.Item39.fourth
#print axioms Fixed50.Parts.Item39.high
#print axioms Fixed50.Parts.Item39.paid
end Fixed50.Parts
