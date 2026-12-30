import F50Transport
import F50Hardness

/- The same table as for all the binary functions. Only the data
   change. Every numerical output, even 7, has a Typed.digits image. -/
namespace Fixed50.Transport
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Hardness (Signals validation visible flatFree)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {p : Word} {d : Code}

def instanceAt (p : Word) (d c : Code) := target p d c (0:Nat)

theorem codePrim (p : Word) (d : Code) :
    Primrec (fun c => Syntax.code (instanceAt p d c)) :=
  (uniform p d (α:=Nat)).comp Primrec.id (.const 0)

theorem reduction (h : Ready p d) (c : Code) :
    Signals (instanceAt p d c) (Code.eval c 0).Dom := by
  have a : Observable.Computes (instanceAt p d c) (fun _ => numeric c (0:Nat)) [] :=
    atInput h c (0:Nat)
  have e : (∃ y, y ∈ numeric c (0:Nat)) ↔ (Code.eval c 0).Dom := by
    rw [← Part.dom_iff_mem]
    rfl
  have b : Signals (instanceAt p d c) (∃ y, y ∈ numeric c (0:Nat)) :=
    Hardness.surfaces a
  exact (propext e) ▸ b

def Hard (p : Word) (d : Code) (E : Tree → Prop) :=
  ∀ P : Word → Prop, (∀ c, P (Syntax.code (instanceAt p d c)) ↔ E (instanceAt p d c)) →
    ¬ComputablePred P ∧ ¬REPred (fun w => ¬P w)

theorem pullback {E : Tree → Prop}
    (j : ∀ c, E (instanceAt p d c) ↔ (Code.eval c 0).Dom) : Hard p d E := by
  intro P agree
  let g := fun c => Syntax.code (instanceAt p d c)
  have f : Computable g := (codePrim p d).to_comp
  have eq (c) : P (g c) ↔ (Code.eval c 0).Dom := (agree c).trans (j c)
  constructor
  · rintro ⟨pred,k⟩
    have t : ComputablePred (fun c => P (g c)) := ⟨fun c => pred (g c),k.comp f⟩
    exact ComputablePred.halting_problem 0 (t.of_eq eq)
  · intro hn
    have t : REPred (fun c => ¬P (g c)) := Partrec.comp hn f
    exact ComputablePred.halting_problem_not_re 0 (t.of_eq (fun c => not_congr (eq c)))

theorem barriers (h : Ready p d) :
    Hard p d Total.Occurs ∧ Hard p d validation ∧ Hard p d visible ∧ Hard p d flatFree :=
  ⟨pullback (fun c => (reduction h c).1),pullback (fun c => (reduction h c).2.1),
    pullback (fun c => (reduction h c).2.2.1),pullback (fun c => (reduction h c).2.2.2)⟩

theorem short (p : Word) (d c : Code) :
    let l := 2*(Index.digits d).length + 8*max (Typed.span c) (Typed.span Typed.previous) + 28
    SizeH.nodes (instanceAt p d c) ≤ 1315677+1296*p.length+16848*l ∧
    Physical.height (instanceAt p d c) ≤ 4347+60*p.length+780*l := by
  have g := dimension p d c (0:Nat)
  have z : (Encodable.encode (0:Nat)+1).log2=0 := by rfl
  rw [z] at g
  have w := Typed.adaptedWidth c
  dsimp only [instanceAt] at *
  constructor <;> omega

end

#print axioms Fixed50.Transport.codePrim
#print axioms Fixed50.Transport.reduction
#print axioms Fixed50.Transport.pullback
#print axioms Fixed50.Transport.barriers
#print axioms Fixed50.Transport.short
end Fixed50.Transport
