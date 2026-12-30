import F50Measure5

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix4 : suffixDim 4 (600443,3145) :=
  inductiveStep (by decide) suffix5 (by decide +kernel)

theorem suffix3 : suffixDim 3 (616367,3155) :=
  inductiveStep (by decide) suffix4 (by decide +kernel)

theorem suffix2 : suffixDim 2 (632195,3165) :=
  inductiveStep (by decide) suffix3 (by decide +kernel)

theorem suffix1 : suffixDim 1 (649235,3175) :=
  inductiveStep (by decide) suffix2 (by decide +kernel)

theorem suffix0 : suffixDim 0 (649407,3185) :=
  inductiveStep (by decide) suffix1 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix4
#print axioms Fixed50.Physical.Measure.suffix3
#print axioms Fixed50.Physical.Measure.suffix2
#print axioms Fixed50.Physical.Measure.suffix1
#print axioms Fixed50.Physical.Measure.suffix0
end Fixed50.Physical.Measure
