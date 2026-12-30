import LeftmostH
namespace MinimalH
open Bare Bare.Tree Contract
def sample (i : Fin 5) : Tree :=
 match i.val with
 | 0 => S
 | 1 => app S S
 | 2 => app (app S S) S
 | 3 => app (app (app S S) S) S
 | _ => app S (app S S)
def probe (a : Tree) (n : Nat) := chain a (List.replicate n S)
def observes (a : Tree) : Bool := match D a with | .yes => true | _ => false
theorem separates : ∀ i j : Fin 5, i ≠ j →
 ∃ k : Fin 4, observes (probe (sample i) k.val) ≠ observes (probe (sample j) k.val) := by
 decide
theorem minimal {A : Type} (e : Tree → A) (f : A → A → A) (acc : A → Bool)
 (comp : ∀ a b, e (app a b) = f (e a) (e b)) (ok : ∀ t, acc (e t) = observes t) :
 Function.Injective (fun i => e (sample i)) := by
 have ext (a b : Tree) (h : e a = e b) (l : List Tree) : e (chain a l) = e (chain b l) := by
   induction l generalizing a b with
   | nil => exact h
   | cons x l ih => exact ih (app a x) (app b x) (by rw [comp,comp,h])
 intro i j h
 apply Classical.byContradiction
 intro hn
 obtain ⟨k,d⟩ := separates i j hn
 apply d
 rw [← ok,← ok,probe,probe,ext (sample i) (sample j) h]
#print axioms minimal
end MinimalH
