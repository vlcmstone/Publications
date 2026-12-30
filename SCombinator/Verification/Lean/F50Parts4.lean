import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item4.rates : List Nat :=
  [3273,3247,3245,3241,3422,0,15,21,25,3388,3394,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633,637,641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,3384,790,794,800,0,812,816,0,826,0]

theorem Item4.write : writeCheck 4 3688 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item4.ports : portsCheck 4 Item4.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item4.low : ten (ask 4 Item4.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item4.second : ten (ask 4 Item4.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item4.third : ten (ask 4 Item4.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item4.fourth : ten (ask 4 Item4.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item4.high : ten (ask 4 Item4.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item4.paid : Fixed50.Grid.Paid 4 :=
  Parts.join 4 3688 Item4.rates Item4.write Item4.ports
    (Parts.assemble Item4.low Item4.second Item4.third Item4.fourth Item4.high)

#print axioms Fixed50.Parts.Item4.write
#print axioms Fixed50.Parts.Item4.ports
#print axioms Fixed50.Parts.Item4.low
#print axioms Fixed50.Parts.Item4.second
#print axioms Fixed50.Parts.Item4.third
#print axioms Fixed50.Parts.Item4.fourth
#print axioms Fixed50.Parts.Item4.high
#print axioms Fixed50.Parts.Item4.paid
end Fixed50.Parts
