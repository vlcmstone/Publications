import F50Measure20

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix19 : suffixDim 19 (401963,2995) :=
  inductiveStep (by decide) suffix20 (by decide +kernel)

theorem suffix18 : suffixDim 18 (412667,3005) :=
  inductiveStep (by decide) suffix19 (by decide +kernel)

theorem suffix17 : suffixDim 17 (423431,3015) :=
  inductiveStep (by decide) suffix18 (by decide +kernel)

theorem suffix16 : suffixDim 16 (434699,3025) :=
  inductiveStep (by decide) suffix17 (by decide +kernel)

theorem suffix15 : suffixDim 15 (445835,3035) :=
  inductiveStep (by decide) suffix16 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix19
#print axioms Fixed50.Physical.Measure.suffix18
#print axioms Fixed50.Physical.Measure.suffix17
#print axioms Fixed50.Physical.Measure.suffix16
#print axioms Fixed50.Physical.Measure.suffix15
end Fixed50.Physical.Measure
