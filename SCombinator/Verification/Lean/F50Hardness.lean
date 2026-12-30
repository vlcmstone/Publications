import F50Observable
import RelayHalting

/- The code of the problem is fixed. The varying data select a program
   in the standard enumeration by a unary word, with no bound on its running time. -/
namespace Fixed50.Hardness
open Bare Relay Free Observable
open Relay.Halting (input problem)
open Nat.Partrec (Code)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

def validation (a : Tree) := ∃ i, 3 ∈ run initial (bits a i)
def visible (a : Tree) := ∃ t, Path a t ∧ Beacon.On t
def flatFree (a : Tree) := ∃ t, Path a t ∧ BareEvent.flat t
def Signals (a : Tree) (d : Prop) :=
  (Total.Occurs a ↔ d) ∧ (validation a ↔ d) ∧ (visible a ↔ d) ∧ (flatFree a ↔ d)

theorem surfaces {a : Tree} {f : Word →. Word} {x : Word} (h : Computes a f x) :
    Signals a (∃ y, y ∈ f x) := by
  by_cases d : ∃ y, y ∈ f x
  · obtain ⟨y,e⟩ := d
    obtain ⟨i,u,_⟩ := h.success y e
    have q := trajectory h.active i
    have eq := (u.2.2.1 i).mpr rfl
    have p := Free.path q.1
    have v := u.2.1 i (Nat.le_refl i)
    have ok : validation a := by
      refine ⟨i,?_⟩
      rw [online,v.2.2]
      simp [Character.output]
    have k : ∃ y, y ∈ f x := ⟨y,e⟩
    exact ⟨iff_of_true ⟨i,_,_,q.1,q.2.2.1,eq⟩ k,iff_of_true ok k,
      iff_of_true ⟨_,p,((readAt _ _).mp v.1).1⟩ k,
      iff_of_true ⟨_,p,q.2.2.2.2.2.mpr eq⟩ k⟩
  · have u := h.divergence d
    refine ⟨iff_of_false ?_ d,iff_of_false ?_ d,iff_of_false ?_ d,iff_of_false ?_ d⟩
    · rintro ⟨i,t,v,g,k,e⟩
      exact (u.1 _ (Free.path g)).2 ((Total.flat k).mpr e)
    · rintro ⟨i,hv⟩
      exact (u.2 i).2.1 hv
    · rintro ⟨t,g,b⟩
      exact (absent t).mp (u.1 t g).1 b
    · rintro ⟨t,g,b⟩
      exact (u.1 t g).2 b

def seedFor (p : Word) (c : Code) := tree p (input c)
theorem uniform (p : Word) : Primrec (fun c => Syntax.code (seedFor p c)) :=
  (Result.prim p).comp (Halting.unaryPrim.comp Primrec.encode)

theorem reduction :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), ∀ c : Code,
      Signals (seedFor (file q (Blocks.twin T)) c) (Code.eval c 0).Dom := by
  obtain ⟨n,T,q,s⟩ := (Observable.universal problem).mp Halting.recursive
  refine ⟨n,T,q,fun c => ?_⟩
  rw [← Halting.domain]
  exact surfaces (s (input c)).2.2.2

def Hard (p : Word) (E : Tree → Prop) :=
  ∀ P : Word → Prop, (∀ c, P (Syntax.code (seedFor p c)) ↔ E (seedFor p c)) →
    ¬ComputablePred P ∧ ¬REPred (fun w => ¬P w)

theorem pullback {p : Word} {E : Tree → Prop}
    (j : ∀ c, E (seedFor p c) ↔ (Code.eval c 0).Dom) : Hard p E := by
  intro P agree
  let g := fun c => Syntax.code (seedFor p c)
  have f : Computable g := (uniform p).to_comp
  have eq (c) : P (g c) ↔ (Code.eval c 0).Dom := (agree c).trans (j c)
  constructor
  · rintro ⟨d,k⟩
    have t : ComputablePred (fun c => P (g c)) := ⟨fun c => d (g c),k.comp f⟩
    exact ComputablePred.halting_problem 0 (t.of_eq eq)
  · intro hn
    have t : REPred (fun c => ¬P (g c)) := Partrec.comp hn f
    exact ComputablePred.halting_problem_not_re 0 (t.of_eq (fun c => not_congr (eq c)))

theorem fixedProgram :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Hard p Total.Occurs ∧ Hard p validation ∧
        Hard p visible ∧ Hard p flatFree := by
  obtain ⟨n,T,q,e⟩ := reduction
  exact ⟨n,T,q,pullback (fun c => (e c).1),pullback (fun c => (e c).2.1),
    pullback (fun c => (e c).2.2.1),pullback (fun c => (e c).2.2.2)⟩

end

#print axioms Fixed50.Hardness.surfaces
#print axioms Fixed50.Hardness.uniform
#print axioms Fixed50.Hardness.reduction
#print axioms Fixed50.Hardness.pullback
#print axioms Fixed50.Hardness.fixedProgram
end Fixed50.Hardness
