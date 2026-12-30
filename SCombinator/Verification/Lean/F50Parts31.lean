import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item31.rates : List Nat :=
  [3682,3705,3508,3502,3510,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,111,115,121,125,133,137,143,147,157,161,167,171,179,183,189,193,197,3651,3657,3647,830,834,838,846,850,854,858,870,0,878,886,0,894,0]

theorem Item31.write : writeCheck 31 3685 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item31.ports : portsCheck 31 Item31.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item31.low : ten (ask 31 Item31.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item31.second : ten (ask 31 Item31.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item31.third : ten (ask 31 Item31.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item31.fourth : ten (ask 31 Item31.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item31.high : ten (ask 31 Item31.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item31.paid : Fixed50.Grid.Paid 31 :=
  Parts.join 31 3685 Item31.rates Item31.write Item31.ports
    (Parts.assemble Item31.low Item31.second Item31.third Item31.fourth Item31.high)

#print axioms Fixed50.Parts.Item31.write
#print axioms Fixed50.Parts.Item31.ports
#print axioms Fixed50.Parts.Item31.low
#print axioms Fixed50.Parts.Item31.second
#print axioms Fixed50.Parts.Item31.third
#print axioms Fixed50.Parts.Item31.fourth
#print axioms Fixed50.Parts.Item31.high
#print axioms Fixed50.Parts.Item31.paid
end Fixed50.Parts
