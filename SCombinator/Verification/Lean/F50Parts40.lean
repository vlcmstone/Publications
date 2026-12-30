import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item40.rates : List Nat :=
  [2605,2603,2601,2595,2593,0,21,27,31,39,43,49,53,57,69,73,79,83,91,95,101,105,109,2722,2720,607,611,617,621,625,635,639,645,649,653,657,671,675,681,685,689,699,703,709,713,717,721,725,729,0,737,741,0,749,0]

theorem Item40.write : writeCheck 40 2730 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item40.ports : portsCheck 40 Item40.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item40.low : ten (ask 40 Item40.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item40.second : ten (ask 40 Item40.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item40.third : ten (ask 40 Item40.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item40.fourth : ten (ask 40 Item40.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item40.high : ten (ask 40 Item40.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item40.paid : Fixed50.Grid.Paid 40 :=
  Parts.join 40 2730 Item40.rates Item40.write Item40.ports
    (Parts.assemble Item40.low Item40.second Item40.third Item40.fourth Item40.high)

#print axioms Fixed50.Parts.Item40.write
#print axioms Fixed50.Parts.Item40.ports
#print axioms Fixed50.Parts.Item40.low
#print axioms Fixed50.Parts.Item40.second
#print axioms Fixed50.Parts.Item40.third
#print axioms Fixed50.Parts.Item40.fourth
#print axioms Fixed50.Parts.Item40.high
#print axioms Fixed50.Parts.Item40.paid
end Fixed50.Parts
