import RelayTotal
import Mathlib.Computability.Halting

/- Fixed input 0 for the standard halting problem. The reduction uses
   unary words only. No efficiency property is claimed for this numbering. -/
namespace Relay.Halting
open Bare Compile Blocks Total
open Standard (Words)
open Nat.Partrec (Code)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def unary (n : ℕ) : Words := Nat.rec (motive:=fun _ => Words) [] (fun _ x => false::x) n
theorem unaryPrim : Primrec unary :=
  Primrec.nat_rec₁ (f:=fun _ x => false::x) ([] : Words)
    (Primrec.list_cons.comp (.const false) Primrec.snd).to₂
theorem length (n : ℕ) : (unary n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def problem (w : Words) : Part Words :=
  (Code.eval (Denumerable.ofNat Code w.length) 0).map (fun _ => [])
theorem recursive : Partrec problem := by
  have c : Computable (fun w : Words => Denumerable.ofNat Code w.length) :=
    ((Primrec.ofNat Code).comp Primrec.list_length).to_comp
  exact (Code.eval_part.comp c (Computable.const 0)).map
    (g:=fun (_ : Words) (_ : ℕ) => ([] : Words)) (Computable.const []).to₂

def input (c : Code) := unary (Encodable.encode c)
theorem domain (c : Code) : (∃ y, y ∈ problem (input c)) ↔ (Code.eval c 0).Dom := by
  rw [← Part.dom_iff_mem,problem,input,length,Denumerable.ofNat_encode]
  rfl

def instanceTree (v : Version) {n : ℕ} (T : Tape.TM n) (q : Fin n) (c : Code) :=
  machine v (rom T q) (Standard.input (input c))
theorem uniform (v : Version) {n} (T : Tape.TM n) (q : Fin n) :
    Primrec (fun c => Syntax.code (instanceTree v T q c)) := by
  have g : Primrec input := unaryPrim.comp Primrec.encode
  apply ((Transfer.treePrim v (layout v n T q)).comp g).of_eq
  intro c
  rw [Transfer.tree,exactSeed]
  rfl

theorem reduction :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) (c : Code),
      Occurs (instanceTree v T q c) ↔ (Code.eval c 0).Dom := by
  obtain ⟨n,T,q,h⟩ := (JointGraph.words problem).mp recursive
  refine ⟨n,T,q,fun v c => ?_⟩
  rw [instanceTree,occurs (h v (input c)),← domain]
  constructor
  · rintro ⟨_,y,d,_⟩
    exact ⟨y,d⟩
  · rintro ⟨y,d⟩
    exact ⟨_,y,d,rfl⟩

/-- A decision algorithm may return anything on malformed codes and on
    any other tree. Even the restriction to this family would suffice. -/
theorem hard :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) (P : Words → Prop),
      (∀ c, P (Syntax.code (instanceTree v T q c)) ↔ Occurs (instanceTree v T q c)) →
      ¬ComputablePred P ∧ ¬REPred (fun w => ¬P w) := by
  obtain ⟨n,T,q,h⟩ := reduction
  refine ⟨n,T,q,fun v P agree => ?_⟩
  let f := fun c => Syntax.code (instanceTree v T q c)
  have g : Computable f := (uniform v T q).to_comp
  have eq (c) : P (f c) ↔ (Code.eval c 0).Dom := (agree c).trans (h v c)
  constructor
  · rintro ⟨d,k⟩
    have key : ComputablePred (fun c => P (f c)) :=
      ⟨fun c => d (f c),k.comp g⟩
    exact ComputablePred.halting_problem 0 (key.of_eq eq)
  · intro hn
    have key : REPred (fun c => ¬P (f c)) := Partrec.comp hn g
    exact ComputablePred.halting_problem_not_re 0 (key.of_eq (fun c => not_congr (eq c)))

def language (w : Words) := ∃ t, Syntax.code t = w ∧ Occurs t
theorem undecidable : ¬ComputablePred language ∧ ¬REPred (fun w => ¬language w) := by
  obtain ⟨n,T,q,h⟩ := hard
  apply h .relay language
  intro c
  constructor
  · rintro ⟨t,e,d⟩
    exact Syntax.injective e ▸ d
  · exact fun d => ⟨_,rfl,d⟩

end
#print axioms Relay.Halting.unaryPrim
#print axioms Relay.Halting.recursive
#print axioms Relay.Halting.domain
#print axioms Relay.Halting.uniform
#print axioms Relay.Halting.reduction
#print axioms Relay.Halting.hard
#print axioms Relay.Halting.undecidable
end Relay.Halting
