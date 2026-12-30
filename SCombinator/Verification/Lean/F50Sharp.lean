import F50Resolved
import F50Compact

/- The two observations need no side channel. The complete characterization
   holds for each separately. For any one program, the quantitative and
   multibranch conclusions still hold on precisely that same seed. -/
namespace Fixed50.Sharp
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame encodeAt)
open Fixed50.Result (tree)
open Fixed50.WordRoot (Program)
open Fixed50.Compact (Chosen Reports Device AtDate)
open Fixed50.ExactDecoders (early complete)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {c : Code}
  {f : Word →. Word} {x : Word}

structure Run (q : Fin n) (T : Tape.TM n) (c : Code) (f : Word →. Word) (x : Word) : Prop where
  full : Resolved.Run q T c f x
  alone : ∀ (k : Device), Chosen k → ∀ y, y ∈ f x ↔
    Reports k (tree (file q (Blocks.twin T)) (frame c x)) y
  agree : ∀ y, y ∈ f x →
    let a := tree (file q (Blocks.twin T)) (frame c x)
    ∃! j, AtDate early a y j ∧ AtDate complete a y j

theorem extend (h : Resolved.Run q T c f x) : Run q T c f x :=
  ⟨h,fun _ s _ => Compact.reads h.full.readers.common s,
    fun _ e => Compact.date h.full.readers.common e⟩

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d u : Code),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
      Transport.Interface p d ∧ Exchange.Bidirectional p u ∧
      (∀ c x, Index.number (frame c x)=c ∧ Index.rest (frame c x)=x ∧
        Run q T c (applyCode c) x) ∧
      (∀ k : Device, Chosen k → ∀ f : Word →. Word,
        Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports k (tree p (frame c x)) y) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, Run q T c f x) := by
  obtain ⟨n,T,q,d,u,s,pr,b,g,h,j⟩ := Resolved.fixed
  refine ⟨n,T,q,d,u,s,pr,b,g,?_,?_,?_⟩
  · intro c x
    obtain ⟨e,z,r⟩ := h c x
    exact ⟨e,z,extend r⟩
  · intro k m f
    exact Compact.universal (fun c x => (h c x).2.2.full.readers.common) f m
  intro f
  constructor
  · intro e
    obtain ⟨c,r⟩ := (j f).mp e
    exact ⟨c,fun x => extend (r x)⟩
  · rintro ⟨c,r⟩
    exact (j f).mpr ⟨c,fun x => (r x).full⟩

end
#print axioms Fixed50.Sharp.extend
#print axioms Fixed50.Sharp.fixed
end Fixed50.Sharp
