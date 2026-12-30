import F50Measure10

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix9 : suffixDim 9 (525251,3095) :=
  inductiveStep (by decide) suffix10 (by decide +kernel)

theorem suffix8 : suffixDim 8 (537227,3105) :=
  inductiveStep (by decide) suffix9 (by decide +kernel)

theorem suffix7 : suffixDim 7 (548651,3115) :=
  inductiveStep (by decide) suffix8 (by decide +kernel)

theorem suffix6 : suffixDim 6 (564011,3125) :=
  inductiveStep (by decide) suffix7 (by decide +kernel)

theorem suffix5 : suffixDim 5 (582275,3135) :=
  inductiveStep (by decide) suffix6 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix9
#print axioms Fixed50.Physical.Measure.suffix8
#print axioms Fixed50.Physical.Measure.suffix7
#print axioms Fixed50.Physical.Measure.suffix6
#print axioms Fixed50.Physical.Measure.suffix5
end Fixed50.Physical.Measure
