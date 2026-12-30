import F50Measure40

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix39 : suffixDim 39 (99479,2013) :=
  inductiveStep (by decide) suffix40 (by decide +kernel)

theorem suffix38 : suffixDim 38 (115057,2023) :=
  inductiveStep (by decide) suffix39 (by decide +kernel)

theorem suffix37 : suffixDim 37 (134881,2815) :=
  inductiveStep (by decide) suffix38 (by decide +kernel)

theorem suffix36 : suffixDim 36 (149509,2825) :=
  inductiveStep (by decide) suffix37 (by decide +kernel)

theorem suffix35 : suffixDim 35 (163369,2835) :=
  inductiveStep (by decide) suffix36 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix39
#print axioms Fixed50.Physical.Measure.suffix38
#print axioms Fixed50.Physical.Measure.suffix37
#print axioms Fixed50.Physical.Measure.suffix36
#print axioms Fixed50.Physical.Measure.suffix35
end Fixed50.Physical.Measure
