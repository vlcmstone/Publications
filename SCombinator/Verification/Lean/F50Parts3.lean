import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item3.rates : List Nat :=
  [3211,3185,3183,3179,3329,0,15,21,25,3326,3332,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633,637,641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,3322,790,794,800,0,812,816,0,826,0]

theorem Item3.write : writeCheck 3 3626 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item3.ports : portsCheck 3 Item3.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item3.low : ten (ask 3 Item3.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item3.second : ten (ask 3 Item3.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item3.third : ten (ask 3 Item3.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item3.fourth : ten (ask 3 Item3.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item3.high : ten (ask 3 Item3.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item3.paid : Fixed50.Grid.Paid 3 :=
  Parts.join 3 3626 Item3.rates Item3.write Item3.ports
    (Parts.assemble Item3.low Item3.second Item3.third Item3.fourth Item3.high)

#print axioms Fixed50.Parts.Item3.write
#print axioms Fixed50.Parts.Item3.ports
#print axioms Fixed50.Parts.Item3.low
#print axioms Fixed50.Parts.Item3.second
#print axioms Fixed50.Parts.Item3.third
#print axioms Fixed50.Parts.Item3.fourth
#print axioms Fixed50.Parts.Item3.high
#print axioms Fixed50.Parts.Item3.paid
end Fixed50.Parts
