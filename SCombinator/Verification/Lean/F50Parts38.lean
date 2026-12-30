import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item38.rates : List Nat :=
  [3787,3621,3601,3743,3591,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3762,3758,769,773,777,785,789,793,0,807,811,0,823,0]

theorem Item38.write : writeCheck 38 3758 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item38.ports : portsCheck 38 Item38.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item38.low : ten (ask 38 Item38.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item38.second : ten (ask 38 Item38.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item38.third : ten (ask 38 Item38.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item38.fourth : ten (ask 38 Item38.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item38.high : ten (ask 38 Item38.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item38.paid : Fixed50.Grid.Paid 38 :=
  Parts.join 38 3758 Item38.rates Item38.write Item38.ports
    (Parts.assemble Item38.low Item38.second Item38.third Item38.fourth Item38.high)

#print axioms Fixed50.Parts.Item38.write
#print axioms Fixed50.Parts.Item38.ports
#print axioms Fixed50.Parts.Item38.low
#print axioms Fixed50.Parts.Item38.second
#print axioms Fixed50.Parts.Item38.third
#print axioms Fixed50.Parts.Item38.fourth
#print axioms Fixed50.Parts.Item38.high
#print axioms Fixed50.Parts.Item38.paid
end Fixed50.Parts
