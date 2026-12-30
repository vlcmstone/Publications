import F50Measure15

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix14 : suffixDim 14 (458999,3045) :=
  inductiveStep (by decide) suffix15 (by decide +kernel)

theorem suffix13 : suffixDim 13 (472115,3055) :=
  inductiveStep (by decide) suffix14 (by decide +kernel)

theorem suffix12 : suffixDim 12 (487511,3065) :=
  inductiveStep (by decide) suffix13 (by decide +kernel)

theorem suffix11 : suffixDim 11 (500435,3075) :=
  inductiveStep (by decide) suffix12 (by decide +kernel)

theorem suffix10 : suffixDim 10 (512627,3085) :=
  inductiveStep (by decide) suffix11 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix14
#print axioms Fixed50.Physical.Measure.suffix13
#print axioms Fixed50.Physical.Measure.suffix12
#print axioms Fixed50.Physical.Measure.suffix11
#print axioms Fixed50.Physical.Measure.suffix10
end Fixed50.Physical.Measure
