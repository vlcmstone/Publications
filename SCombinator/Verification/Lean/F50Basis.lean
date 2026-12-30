import F50Certification

/- A separately checkable application rule. The last premise describes
   the actual bank, including the initial layer. -/
namespace Fixed50.Certification

theorem finish
    (value : ∀ (_bank : Simulation.Laws), Transcript.Claim)
    (multi : ∀ (_bank : Simulation.Laws), Multiway)
    (time : ∀ (_bank : Simulation.Laws), Timing)
    (general : ∀ (_bank : Simulation.Laws) (_multi : Multiway) (_time : Timing)
      (_known : Transcript.Claim), Claim)
    (bank : Simulation.Laws) : Claim :=
  general bank (multi bank) (time bank) (value bank)

#print axioms Fixed50.Certification.finish
end Fixed50.Certification
