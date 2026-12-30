import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem initialQuestions : Boundaries.Questions .load Initial.headPart Initial.toLane :=
  questions (m:=raw) (rates:=[0,967,977,963,764,768,772,776,780,784,788,792,796,800,804,808,812,816,820,824,828,832,836,840,844,848,852,856,860,864,868,872,876,880,884,888,892,896,900,904,908,912,916,920,0,928,932,0,940,0])
    (by with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩)

theorem initialLaw : Boundaries.Initial := Initial.init initialQuestions

#print axioms Fixed50.Grid.initialQuestions
#print axioms Fixed50.Grid.initialLaw
end Fixed50.Grid
