import F50Above

/- The hypotheses refer to the branch of the given table, even when
   its two columns differ. Wave fairness and maximality stay separate. -/
namespace Fixed50.Conclusion
open Bare Relay Free Physical
open Relay.Early (Seek)
open Relay.Look (arms scan)
open Relay.Interleaved (Across)
open Relay.InnerAudit (Through)
open Fixed50.View (W V)
open Fixed50.Projection (reaches atRoot)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

structure Network {n : Nat} (p : Fin n) (M : ROM.Machine n) (z : Word) : Prop where
  guarantees : Unified.Bundle p M z
  initial : W n (atInput p M z)=atRoot p z ∧ V n (atInput p M z)=atRoot p z
  every : ∀ x, Path (atInput p M z) x → Above p M z x
  budget : ∀ x y a b, Sites.At (atInput p M z) x → Seek x y →
    arms (Relay.Look.scan y).2=some (a,b) → Early.search (19*Physical.height x) x=some y
  language : ∀ J U, reaches n (atInput p M z) J U ↔
    Focus.Schedule (Numbering.normalized p M) (atRoot p z) J U
  maximal : ∀ i : Bool,
    let x := atInput p M z
    let d := Numbering.label p (Report.action M i (Contract.input p z))
    ∃ k, ∀ j ≥ k,
      (∀ y, Across j x y → V n y [i]=some d ∧ W n y [i]=some d) ∧
      (∃ y, Across j x y ∧ Through j x y) ∧
      (∃ t, Through j x t ∧ V n t [i]=none ∧ W n t [i]=none ∧ ¬Across j x t)
  terminal : ∀ e, LogProof.Result (M false) (Contract.input p z) e →
    let x := atInput p M z
    (∃ k, ∀ j ≥ k, Beacon.On (Beacon.rounds x j) ∧ Interfaces.stream (Beacon.rounds x j)=e) ∧
      ∀ k, ∃ y, Through k x y ∧ ¬Beacon.On y

theorem network {n : Nat} (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Network p M z :=
  ⟨Unified.everyTable p M z, Projection.initial p M z, fun _ h => above h,
    fun _ _ _ _ h s a => Screen.local_head_budget h s a, Projection.complete p M z,
    Waves.separation p M z, InnerProof.contrast p M z⟩

end

#print axioms Fixed50.Conclusion.network
end Fixed50.Conclusion
