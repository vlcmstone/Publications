import F50Inner
import F50View
import RelayInnerFailure

/- No assumption of existence of a first exit, and no use of monotonicity
   or totality of W. Each call to the actual bounded reader fails to find
   a nonempty address. -/
namespace Fixed50.InnerProof
open Bare Bare.Tree Free Relay Physical
open LeftmostH (Step)
open BeaconInner (rounds)
open Relay.InnerAudit (Through count Wave innermost clean_iff inactive Covers)
open View (V W poll)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}

theorem obstruction (w : Word) (j : Nat) :
    let x := rounds (seed w) j
    Through j (seed w) x ∧ Wave x (Inner.round x) ∧ (∃ t, Step x t) ∧
    ¬Beacon.On x ∧ Look.scan x=([],none) ∧
    ∀ y, Early.Seek x y → Look.arms (Look.scan y).2=none := by
  intro x
  have g : Through j (seed w) x := count _ _
  have f : Path (seed w) x := g.path
  have u := noTag w j
  obtain ⟨k,d⟩ := avoids w j
  refine ⟨g,innermost.wave _,?_,k,u.scan,fun _ h => refuse u (Backwards.start w f) h⟩
  by_contra e
  apply d
  rw [← clean_iff,inactive]
  exact fun _ j => e ⟨_,j⟩

theorem blind (q : Fin n) (M : ROM.Machine n) (z : Word) (j : Nat) :
    let x := rounds (atInput q M z) j
    Through j (atInput q M z) x ∧ ¬Beacon.On x ∧ ∀ s, s≠[] →
      V n x s=none ∧ W n x s=none ∧
      ∀ k d, poll n k x s=some d → d=none := by
  intro x
  obtain ⟨g,_,_,a,u,b⟩ := obstruction (channel (file q M) z) j
  have f : Path (atInput q M z) x := g.path
  change Look.scan x=([],none) at u
  refine ⟨g,a,?_⟩
  intro s ne
  cases s with
  | nil => contradiction
  | cons i s =>
    have off (k : Nat) (d : Option (Look.Label n)) (r : poll n k x (i::s)=some d) :
        d=none := by
      rw [View.header f,Early.localRead,Early.first] at r
      cases h : Early.search k x with
      | none => rw [h] at r; contradiction
      | some y =>
        have w := b y (Early.searchOK h)
        rw [h,Option.map_some,w] at r
        change Early.watch (ROM.zero q) k (i::s) (Contract.input (ROM.zero q) z) x=some d at r
        rw [Early.watch,u] at r
        exact (Option.some.inj r).symm
    refine ⟨?_,?_,off⟩
    · rw [View.knows f,Look.walk,u]; rfl
    · unfold W
      split
      · rename_i h
        obtain ⟨k,e⟩ := h.choose_spec
        exact off k _ e
      · rfl

theorem defeats (q : Fin n) (M : ROM.Machine n) (z s : Word) (e : s≠[]) :
    ¬ Covers (V n) (atInput q M z) s ∧ ¬ Covers (W n) (atInput q M z) s := by
  constructor <;> rintro ⟨k,f⟩ <;>
    obtain ⟨g,_,b⟩ := blind q M z k <;>
    have h := f _ (le_refl _) _ g
  · rw [(b s e).1] at h; contradiction
  · rw [(b s e).2.1] at h; contradiction

theorem child (q : Fin n) (M : ROM.Machine n) (z : Word) (i : Bool) :
    View.target q M z [i] =
      some (Numbering.label q (Report.action M i (Contract.input q z))) ∧
    ¬ Covers (V n) (atInput q M z) [i] ∧ ¬ Covers (W n) (atInput q M z) [i] := by
  refine ⟨?_,defeats q M z [i] (by simp)⟩
  unfold View.target
  have hx : Forest.source M [i] (Contract.input q z) = some (Report.action M i (Contract.input q z)) :=
    Report.child (s:=[]) rfl i
  rw [hx]; rfl

theorem contrast (q : Fin n) (M : ROM.Machine n) (z e : Word)
    (g : LogProof.Result (M false) (Contract.input q z) e) :
    let x := atInput q M z
    (∃ k, ∀ j ≥ k, Beacon.On (Beacon.rounds x j) ∧ Interfaces.stream (Beacon.rounds x j)=e) ∧
      ∀ k, ∃ y, Through k x y ∧ ¬Beacon.On y := by
  intro x
  have h := (Result.tape q M z (R:=LogProof.Result (M false) (Contract.input q z))
    (fun _ => Iff.rfl)).2 e
  refine ⟨h.2.2.2.2.2.2.2.2.mp g,?_⟩
  intro k
  exact ⟨_,count _ k,(avoids (channel (file q M) z) k).1⟩

#print axioms Fixed50.InnerProof.obstruction
#print axioms Fixed50.InnerProof.blind
#print axioms Fixed50.InnerProof.defeats
#print axioms Fixed50.InnerProof.child
#print axioms Fixed50.InnerProof.contrast
end Fixed50.InnerProof
