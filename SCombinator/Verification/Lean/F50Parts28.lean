import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item28.rates : List Nat :=
  [3177,2982,2980,2974,2982,0,21,25,33,37,41,51,55,59,67,71,75,87,91,95,103,107,111,121,125,129,137,141,145,3117,382,3107,603,607,613,617,621,631,635,641,645,649,653,667,671,677,681,685,695,0,705,709,0,717,0]

theorem Item28.write : writeCheck 28 3121 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item28.ports : portsCheck 28 Item28.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item28.low : ten (ask 28 Item28.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item28.second : ten (ask 28 Item28.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item28.third : ten (ask 28 Item28.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item28.fourth : ten (ask 28 Item28.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item28.high : ten (ask 28 Item28.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item28.paid : Fixed50.Grid.Paid 28 :=
  Parts.join 28 3121 Item28.rates Item28.write Item28.ports
    (Parts.assemble Item28.low Item28.second Item28.third Item28.fourth Item28.high)

#print axioms Fixed50.Parts.Item28.write
#print axioms Fixed50.Parts.Item28.ports
#print axioms Fixed50.Parts.Item28.low
#print axioms Fixed50.Parts.Item28.second
#print axioms Fixed50.Parts.Item28.third
#print axioms Fixed50.Parts.Item28.fourth
#print axioms Fixed50.Parts.Item28.high
#print axioms Fixed50.Parts.Item28.paid
end Fixed50.Parts
