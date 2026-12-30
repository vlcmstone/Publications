import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item18.rates : List Nat :=
  [2785,2777,2775,2950,2761,0,21,27,31,35,45,49,55,59,63,75,79,85,89,93,103,107,113,117,121,2898,410,414,418,426,430,434,444,448,452,460,464,468,480,484,488,496,500,504,514,518,522,530,534,0,542,546,0,554,0]

theorem Item18.write : writeCheck 18 2862 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item18.ports : portsCheck 18 Item18.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item18.low : ten (ask 18 Item18.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item18.second : ten (ask 18 Item18.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item18.third : ten (ask 18 Item18.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item18.fourth : ten (ask 18 Item18.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item18.high : ten (ask 18 Item18.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item18.paid : Fixed50.Grid.Paid 18 :=
  Parts.join 18 2862 Item18.rates Item18.write Item18.ports
    (Parts.assemble Item18.low Item18.second Item18.third Item18.fourth Item18.high)

#print axioms Fixed50.Parts.Item18.write
#print axioms Fixed50.Parts.Item18.ports
#print axioms Fixed50.Parts.Item18.low
#print axioms Fixed50.Parts.Item18.second
#print axioms Fixed50.Parts.Item18.third
#print axioms Fixed50.Parts.Item18.fourth
#print axioms Fixed50.Parts.Item18.high
#print axioms Fixed50.Parts.Item18.paid
end Fixed50.Parts
