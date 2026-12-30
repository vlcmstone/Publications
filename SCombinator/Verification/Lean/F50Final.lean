import F50Basis
import F50CertifiedNetwork
import F50StructuralBank

/- Same type as Certification.closed. Only the proof of the physical
   bank has changed. There is no hypothesis on a table or evaluator. -/
namespace Fixed50

theorem Final : Certification.Claim :=
  Certification.finish Transcript.ofLaws Certification.network
    Certification.timing Certification.assemble Reserves.laws

#print axioms Fixed50.Final
end Fixed50
