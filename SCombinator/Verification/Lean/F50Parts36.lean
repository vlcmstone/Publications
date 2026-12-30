import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item36.rates : List Nat :=
  [3112,2948,2938,2942,2944,0,23,27,35,39,43,53,57,61,69,73,77,81,95,99,103,111,115,119,129,133,137,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,3085,3081,553,557,563,567,0,581,585,0,595,0]

theorem Item36.write : writeCheck 36 3175 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item36.ports : portsCheck 36 Item36.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item36.low : ten (ask 36 Item36.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item36.second : ten (ask 36 Item36.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item36.third : ten (ask 36 Item36.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item36.fourth : ten (ask 36 Item36.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item36.high : ten (ask 36 Item36.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item36.paid : Fixed50.Grid.Paid 36 :=
  Parts.join 36 3175 Item36.rates Item36.write Item36.ports
    (Parts.assemble Item36.low Item36.second Item36.third Item36.fourth Item36.high)

#print axioms Fixed50.Parts.Item36.write
#print axioms Fixed50.Parts.Item36.ports
#print axioms Fixed50.Parts.Item36.low
#print axioms Fixed50.Parts.Item36.second
#print axioms Fixed50.Parts.Item36.third
#print axioms Fixed50.Parts.Item36.fourth
#print axioms Fixed50.Parts.Item36.high
#print axioms Fixed50.Parts.Item36.paid
end Fixed50.Parts
