import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item37.rates : List Nat :=
  [3594,3397,3399,3393,3399,0,15,21,25,3709,3715,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633,637,641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,3705,790,794,800,0,812,816,0,826,0]

theorem Item37.write : writeCheck 37 3898 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item37.ports : portsCheck 37 Item37.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item37.low : ten (ask 37 Item37.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item37.second : ten (ask 37 Item37.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item37.third : ten (ask 37 Item37.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item37.fourth : ten (ask 37 Item37.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item37.high : ten (ask 37 Item37.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item37.paid : Fixed50.Grid.Paid 37 :=
  Parts.join 37 3898 Item37.rates Item37.write Item37.ports
    (Parts.assemble Item37.low Item37.second Item37.third Item37.fourth Item37.high)

#print axioms Fixed50.Parts.Item37.write
#print axioms Fixed50.Parts.Item37.ports
#print axioms Fixed50.Parts.Item37.low
#print axioms Fixed50.Parts.Item37.second
#print axioms Fixed50.Parts.Item37.third
#print axioms Fixed50.Parts.Item37.fourth
#print axioms Fixed50.Parts.Item37.high
#print axioms Fixed50.Parts.Item37.paid
end Fixed50.Parts
