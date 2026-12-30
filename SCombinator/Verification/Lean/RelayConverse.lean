import RelayRead
import Mathlib.Computability.Partrec

/- Searching H. The result uses functionality of the claimed graph, not
   an assumption that all finite terms preserve their first readout. -/
namespace Relay.Syntax
open Bare
variable {α β : Type} [Primcodable α] [Primcodable β]

def sample (s : Bits) (i : ℕ) := (run s i).bind read
theorem samplePrim : Primrec₂ sample :=
  (Primrec.option_bind₁ readPrim).comp₂ runPrim
theorem sampleCode (t : Tree) (i : ℕ) (w : Bits) :
    sample (code t) i = some w ↔
      ∃ u, orbit t i = some u ∧ Beacon.On u ∧ Durable.read u = w := by
  rw [sample,runCode]
  cases e : orbit t i <;> simp [readCode]
theorem answer (t : Tree) (w : Bits) :
    Beacon.Answer orbit t w ↔ ∃ i, sample (code t) i = some w := by
  simp only [Beacon.Answer,sampleCode]

theorem search {f : α →. β} (b : α → ℕ → Option β) (hb : Computable₂ b)
    (exactGraph : ∀ a y, y ∈ f a ↔ ∃ i, b a i = some y) : Partrec f := by
  refine (Partrec.rfindOpt hb).of_eq (fun a => Part.ext (fun y => ?_))
  constructor
  · intro h
    exact (exactGraph a y).mpr (Nat.rfindOpt_spec h)
  · intro h
    obtain ⟨i,e⟩ := (exactGraph a y).mp h
    have d : (Nat.rfindOpt (b a)).Dom := Nat.rfindOpt_dom.mpr ⟨i,y,e⟩
    have k := Part.get_mem d
    have j := (exactGraph a _).mpr (Nat.rfindOpt_spec k)
    rw [Part.mem_unique h j]
    exact k

theorem converse {f : α →. Bits} (seed : α → Tree)
    (encoder : Computable (fun x => code (seed x)))
    (law : ∀ x w, Beacon.Answer orbit (seed x) w ↔ w ∈ f x) : Partrec f := by
  refine search (fun x i => sample (code (seed x)) i)
    (samplePrim.to_comp.comp (encoder.comp Computable.fst) Computable.snd).to₂ ?_
  intro x w
  exact (law x w).symm.trans (answer _ _)

theorem decoded {f : α →. β} (seed : α → Tree) (out : Bits → β)
    (encoder : Computable (fun x => code (seed x))) (decoder : Computable out)
    (law : ∀ x y, y ∈ f x ↔ ∃ w, Beacon.Answer orbit (seed x) w ∧ out w = y) :
    Partrec f := by
  have g : Computable (fun p : α × ℕ => sample (code (seed p.1)) p.2) :=
    samplePrim.to_comp.comp (encoder.comp Computable.fst) Computable.snd
  have q : Computable (fun p : α × ℕ => (sample (code (seed p.1)) p.2).map out) :=
    Computable.option_map g (decoder.comp Computable.snd).to₂
  refine search (fun x i => (sample (code (seed x)) i).map out) q.to₂ ?_
  intro x y
  rw [law]
  constructor
  · rintro ⟨w,h,rfl⟩
    obtain ⟨i,j⟩ := (answer _ _).mp h
    exact ⟨i,by rw [j]; rfl⟩
  · rintro ⟨i,h⟩
    cases e : sample (code (seed x)) i with
    | none => rw [e] at h; contradiction
    | some w =>
      exact ⟨w,(answer _ _).mpr ⟨i,e⟩,by simpa [e] using h⟩
#print axioms Relay.Syntax.samplePrim
#print axioms Relay.Syntax.sampleCode
#print axioms Relay.Syntax.answer
#print axioms Relay.Syntax.search
#print axioms Relay.Syntax.converse
#print axioms Relay.Syntax.decoded
end Relay.Syntax
