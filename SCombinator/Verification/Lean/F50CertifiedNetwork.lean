import F50Certification
import F50Lawful

namespace Fixed50.Certification

theorem network (bank : Simulation.Laws) : Multiway := by
  intro n q M z
  exact Conclusion.networkVia (lawForGrid:=bank) q M z

#print axioms Fixed50.Certification.network
end Fixed50.Certification
