import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item33.rates : List Nat :=
  [3432,3570,3412,3394,3378,0,23,29,33,41,45,51,55,59,71,75,81,85,93,97,103,107,111,125,129,135,139,147,151,157,161,165,177,181,187,191,199,203,209,213,217,3549,3545,769,773,777,785,789,793,0,807,811,0,823,0]

theorem Item33.write : writeCheck 33 3561 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item33.ports : portsCheck 33 Item33.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item33.low : ten (ask 33 Item33.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item33.second : ten (ask 33 Item33.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item33.third : ten (ask 33 Item33.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item33.fourth : ten (ask 33 Item33.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item33.high : ten (ask 33 Item33.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item33.paid : Fixed50.Grid.Paid 33 :=
  Parts.join 33 3561 Item33.rates Item33.write Item33.ports
    (Parts.assemble Item33.low Item33.second Item33.third Item33.fourth Item33.high)

#print axioms Fixed50.Parts.Item33.write
#print axioms Fixed50.Parts.Item33.ports
#print axioms Fixed50.Parts.Item33.low
#print axioms Fixed50.Parts.Item33.second
#print axioms Fixed50.Parts.Item33.third
#print axioms Fixed50.Parts.Item33.fourth
#print axioms Fixed50.Parts.Item33.high
#print axioms Fixed50.Parts.Item33.paid
end Fixed50.Parts
