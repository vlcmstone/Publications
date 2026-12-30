import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item21.rates : List Nat :=
  [3000,2838,2834,2826,2836,0,25,29,37,41,45,55,59,63,71,75,79,83,97,101,105,113,117,121,131,135,139,147,151,155,159,163,2977,2973,647,651,657,661,665,675,679,685,689,693,705,709,715,719,723,0,737,743,0,751,0]

theorem Item21.write : writeCheck 21 2951 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item21.ports : portsCheck 21 Item21.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item21.low : ten (ask 21 Item21.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item21.second : ten (ask 21 Item21.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item21.third : ten (ask 21 Item21.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item21.fourth : ten (ask 21 Item21.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item21.high : ten (ask 21 Item21.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item21.paid : Fixed50.Grid.Paid 21 :=
  Parts.join 21 2951 Item21.rates Item21.write Item21.ports
    (Parts.assemble Item21.low Item21.second Item21.third Item21.fourth Item21.high)

#print axioms Fixed50.Parts.Item21.write
#print axioms Fixed50.Parts.Item21.ports
#print axioms Fixed50.Parts.Item21.low
#print axioms Fixed50.Parts.Item21.second
#print axioms Fixed50.Parts.Item21.third
#print axioms Fixed50.Parts.Item21.fourth
#print axioms Fixed50.Parts.Item21.high
#print axioms Fixed50.Parts.Item21.paid
end Fixed50.Parts
