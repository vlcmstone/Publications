import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item29.rates : List Nat :=
  [3620,3612,3446,3440,3448,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,111,115,121,125,133,137,143,147,157,161,167,171,179,183,189,193,197,3589,3595,3585,830,834,838,846,850,854,858,870,0,878,886,0,894,0]

theorem Item29.write : writeCheck 29 3623 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item29.ports : portsCheck 29 Item29.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item29.low : ten (ask 29 Item29.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item29.second : ten (ask 29 Item29.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item29.third : ten (ask 29 Item29.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item29.fourth : ten (ask 29 Item29.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item29.high : ten (ask 29 Item29.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item29.paid : Fixed50.Grid.Paid 29 :=
  Parts.join 29 3623 Item29.rates Item29.write Item29.ports
    (Parts.assemble Item29.low Item29.second Item29.third Item29.fourth Item29.high)

#print axioms Fixed50.Parts.Item29.write
#print axioms Fixed50.Parts.Item29.ports
#print axioms Fixed50.Parts.Item29.low
#print axioms Fixed50.Parts.Item29.second
#print axioms Fixed50.Parts.Item29.third
#print axioms Fixed50.Parts.Item29.fourth
#print axioms Fixed50.Parts.Item29.high
#print axioms Fixed50.Parts.Item29.paid
end Fixed50.Parts
