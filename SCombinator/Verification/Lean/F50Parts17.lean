import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item17.rates : List Nat :=
  [2723,2715,2713,2857,2699,0,21,27,31,35,45,49,55,59,63,75,79,85,89,93,103,107,113,117,121,2836,410,414,418,426,430,434,444,448,452,460,464,468,480,484,488,496,500,504,514,518,522,530,534,0,542,546,0,554,0]

theorem Item17.write : writeCheck 17 2800 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item17.ports : portsCheck 17 Item17.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item17.low : ten (ask 17 Item17.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item17.second : ten (ask 17 Item17.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item17.third : ten (ask 17 Item17.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item17.fourth : ten (ask 17 Item17.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item17.high : ten (ask 17 Item17.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item17.paid : Fixed50.Grid.Paid 17 :=
  Parts.join 17 2800 Item17.rates Item17.write Item17.ports
    (Parts.assemble Item17.low Item17.second Item17.third Item17.fourth Item17.high)

#print axioms Fixed50.Parts.Item17.write
#print axioms Fixed50.Parts.Item17.ports
#print axioms Fixed50.Parts.Item17.low
#print axioms Fixed50.Parts.Item17.second
#print axioms Fixed50.Parts.Item17.third
#print axioms Fixed50.Parts.Item17.fourth
#print axioms Fixed50.Parts.Item17.high
#print axioms Fixed50.Parts.Item17.paid
end Fixed50.Parts
