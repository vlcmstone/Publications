import BeaconFair
import Mathlib.Order.Monotone.Basic

namespace Relay.Views
open Bare Bare.Tree Free
abbrev Word := List Bool
variable {a b c d : Tree}

/-- Fix the other occurrence. These are paths under application, not simultaneous
    updates of all occurrences represented by a shared node. -/
theorem orders (h : Path a b) (k : Path c d) :
    (Path (app a c) (app b c) ∧ Path (app b c) (app b d)) ∧
    (Path (app a c) (app a d) ∧ Path (app a d) (app b d)) :=
  ⟨⟨h.pair (.nil _),Path.pair (.nil _) k⟩,⟨Path.pair (.nil _) k,h.pair (.nil _)⟩⟩

def Cofinal (f : Nat → Tree) :=
  (∀ i, Path (f i) (f (i+1))) ∧ ∀ u, Path (f 0) u → ∃ j, Path u (f j)

theorem eventual (V : Tree → Word → Prop) (s : Tree)
    (mono : ∀ t u w, Path s t → Path t u → V t w → V u w)
    (cover : ∀ w, ∃ t, Path s t ∧ V t w)
    (w : Word) (f : Nat → Tree) (start : f 0=s) (co : Cofinal f) :
    ∃ n, ∀ k, n≤k → V (f k) w := by
  obtain ⟨t,h,g⟩ := cover w
  obtain ⟨i,p⟩ := co.2 t (by rw [start]; exact h)
  exact ⟨i,fun _ e => mono t _ _ h (p.trans (Beacon.span co.1 e)) g⟩

/- Concatenation by a diagonal. A target may equal its predecessor. In this
   case the hypothesis still requires a positive silent extension. -/
structure Prefix (s : Tree) (E : Tree → Tree → Prop) (P : Nat → Tree → Prop) (i : Nat) where
  len : Nat
  val : Nat → Tree
  start : val 0 = s
  legal : ∀ j, j<len → E (val j) (val (j+1))
  last : P i (val len)

variable {s : Tree} {E : Tree → Tree → Prop} {P : Nat → Tree → Prop}
def Longer {i} (p : Prefix s E P i) (q : Prefix s E P (i+1)) :=
  p.len < q.len ∧ ∀ j, j ≤ p.len → p.val j = q.val j
def Extend (E : Tree → Tree → Prop) (P : Nat → Tree → Prop) :=
  ∀ i t, P i t → ∃ d : Nat, 0<d ∧ ∃ f : Nat → Tree,
    f 0=t ∧ (∀ j, j<d → E (f j) (f (j+1))) ∧ P (i+1) (f d)

theorem prolong (h : Extend E P) {i} (p : Prefix s E P i) :
    ∃ q, Longer p q := by
  obtain ⟨d,k,f,g,v,u⟩ := h i _ p.last
  let z := fun j => if j ≤ p.len then p.val j else f (j-p.len)
  have old (j) (l : j ≤ p.len) : z j = p.val j := ite_eq_left l
  have fresh (j) (l : p.len ≤ j) : z j = f (j-p.len) := by
    rcases Nat.eq_or_lt_of_le l with rfl|b
    · simp [z,g]
    · exact ite_eq_right (by omega)
  have e : ∀ j, j < p.len+d → E (z j) (z (j+1)) := by
    intro j b
    by_cases c : j<p.len
    · rw [old j (by omega),old (j+1) (by omega)]
      exact p.legal j c
    · rw [fresh j (by omega),fresh (j+1) (by omega),
          show j+1-p.len = j-p.len+1 by omega]
      exact v _ (by omega)
  have last : P (i+1) (z (p.len+d)) := by
    rw [fresh _ (by omega),show p.len+d-p.len=d by omega]
    exact u
  exact ⟨⟨p.len+d,z,(old 0 (Nat.zero_le _)).trans p.start,e,last⟩,
    by change p.len < p.len+d; omega,fun j l => (old j l).symm⟩

theorem chain (base : P 0 s) (h : Extend E P) :
    ∃ (g : Nat → Tree) (n : Nat → Nat), g 0=s ∧
      (∀ j, E (g j) (g (j+1))) ∧ StrictMono n ∧ ∀ i, P (i+1) (g (n i)) := by
  let start : Prefix s E P 0 := ⟨0,fun _ => s,rfl,by intro j v; omega,base⟩
  let p : (i : Nat) → Prefix s E P i := Nat.rec (motive:=Prefix s E P)
    start (fun _ q => Classical.choose (prolong h q))
  have longer (i) : Longer (p i) (p (i+1)) := Classical.choose_spec (prolong h (p i))
  have bound (i) : i ≤ (p i).len := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (longer i).1
  have keep (i j k : Nat) (e : i≤j) (v : k≤(p i).len) :
      (p i).val k = (p j).val k := by
    induction j, e using Nat.le_induction with
    | base => rfl
    | succ j l ih =>
      have inc : StrictMono (fun t => (p t).len) :=
        strictMono_nat_of_lt_succ (fun t => (longer t).1)
      exact ih.trans ((longer j).2 _ (Nat.le_trans v (inc.monotone l)))
  let g := fun j => (p j).val j
  have legal (j) : E (g j) (g (j+1)) := by
    unfold g
    rw [(longer j).2 _ (bound j)]
    exact (p (j+1)).legal j (bound (j+1))
  refine ⟨g,fun i => (p (i+1)).len,(p 0).start,legal,
    strictMono_nat_of_lt_succ (fun i => (longer (i+1)).1),?_⟩
  intro i
  unfold g
  rw [← keep (i+1) _ _ (bound (i+1)) (Nat.le_refl _)]
  exact (p (i+1)).last

#print axioms Relay.Views.orders
#print axioms Relay.Views.eventual
#print axioms Relay.Views.prolong
#print axioms Relay.Views.chain
end Relay.Views
