import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item14.rates : List Nat :=
  [2597,2595,2593,2587,2583,0,19,25,29,37,41,47,51,61,65,71,75,83,87,93,97,2712,2708,559,563,567,575,579,583,587,599,603,607,615,619,623,627,641,645,649,657,661,665,669,681,685,689,697,701,0,709,713,0,721,0]

theorem Item14.write : writeCheck 14 2726 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item14.ports : portsCheck 14 Item14.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item14.low : ten (ask 14 Item14.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item14.second : ten (ask 14 Item14.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item14.third : ten (ask 14 Item14.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item14.fourth : ten (ask 14 Item14.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item14.high : ten (ask 14 Item14.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item14.paid : Fixed50.Grid.Paid 14 :=
  Parts.join 14 2726 Item14.rates Item14.write Item14.ports
    (Parts.assemble Item14.low Item14.second Item14.third Item14.fourth Item14.high)

#print axioms Fixed50.Parts.Item14.write
#print axioms Fixed50.Parts.Item14.ports
#print axioms Fixed50.Parts.Item14.low
#print axioms Fixed50.Parts.Item14.second
#print axioms Fixed50.Parts.Item14.third
#print axioms Fixed50.Parts.Item14.fourth
#print axioms Fixed50.Parts.Item14.high
#print axioms Fixed50.Parts.Item14.paid
end Fixed50.Parts
