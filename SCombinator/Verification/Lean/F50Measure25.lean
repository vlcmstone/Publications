import F50Measure30

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix29 : suffixDim 29 (256093,2895) :=
  inductiveStep (by decide) suffix30 (by decide +kernel)

theorem suffix28 : suffixDim 28 (269329,2905) :=
  inductiveStep (by decide) suffix29 (by decide +kernel)

theorem suffix27 : suffixDim 27 (282277,2915) :=
  inductiveStep (by decide) suffix28 (by decide +kernel)

theorem suffix26 : suffixDim 26 (295129,2925) :=
  inductiveStep (by decide) suffix27 (by decide +kernel)

theorem suffix25 : suffixDim 25 (307825,2935) :=
  inductiveStep (by decide) suffix26 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix29
#print axioms Fixed50.Physical.Measure.suffix28
#print axioms Fixed50.Physical.Measure.suffix27
#print axioms Fixed50.Physical.Measure.suffix26
#print axioms Fixed50.Physical.Measure.suffix25
end Fixed50.Physical.Measure
