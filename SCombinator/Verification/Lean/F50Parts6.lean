import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item6.rates : List Nat :=
  [2444,2442,2440,2444,2430,0,17,23,27,35,39,45,49,2557,378,382,386,394,398,402,412,416,420,428,432,436,440,444,448,452,456,460,464,468,472,476,480,484,488,492,496,500,504,508,512,516,520,524,528,0,536,540,0,548,0]

theorem Item6.write : writeCheck 6 2673 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item6.ports : portsCheck 6 Item6.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item6.low : ten (ask 6 Item6.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item6.second : ten (ask 6 Item6.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item6.third : ten (ask 6 Item6.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item6.fourth : ten (ask 6 Item6.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item6.high : ten (ask 6 Item6.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item6.paid : Fixed50.Grid.Paid 6 :=
  Parts.join 6 2673 Item6.rates Item6.write Item6.ports
    (Parts.assemble Item6.low Item6.second Item6.third Item6.fourth Item6.high)

#print axioms Fixed50.Parts.Item6.write
#print axioms Fixed50.Parts.Item6.ports
#print axioms Fixed50.Parts.Item6.low
#print axioms Fixed50.Parts.Item6.second
#print axioms Fixed50.Parts.Item6.third
#print axioms Fixed50.Parts.Item6.fourth
#print axioms Fixed50.Parts.Item6.high
#print axioms Fixed50.Parts.Item6.paid
end Fixed50.Parts
