import BeaconFair
namespace Beacon
open Bare Bare.Tree LeftmostH Free Contract
variable {n : Nat} {R : List Bool → Prop} {a b u : Tree} {w : List Bool}
/-- Contract all outermost redexes simultaneously. A normal form stutters. -/
def outer : Tree → Tree
 | S => S
 | app x y =>
   match root (app x y) with
   | some z => z
   | none => app (outer x) (outer y)
theorem outerPath (a : Tree) : Path a (outer a) := by
 induction a with
 | S => exact .nil _
 | app x y ih jh =>
   rw [outer]
   split
   · exact .more (rootStep (by assumption)) (.nil _)
   · exact ih.pair jh
theorem outerProgress (a : Tree) (h : 3 ≤ ar a) : Progress a (outer a) := by
 induction a with
 | S => simp [ar] at h
 | app x y ih _ =>
   obtain ⟨z,k,f⟩ := active (app x y) h
   refine ⟨z,k,?_⟩
   rw [outer]
   rw [LeftmostH.L] at f
   cases r : root (app x y) with
   | some d => rw [r] at f; cases f; exact .nil _
   | none =>
     have v : 3 ≤ ar x := by
       have b := width S (args x [])
       have e : chain S (args x []) = x := build x []
       rw [e,ar] at b
       rw [ar] at h
       match g : args x [] with
       | [] | [_] => rw [g] at b; simp at b; omega
       | [p,q] => rw [g] at e; rw [← e] at r; contradiction
       | _::_::_::_ => rw [g] at b; simp at b; omega
     obtain ⟨t,c,d⟩ := ih v
     obtain ⟨s,a1,a2⟩ := active x v
     rw [c] at a1; cases a1
     rw [r] at f
     simp only [a2,Option.some.injEq] at f
     subst z
     exact d.pair (outerPath _)
def rounds (a : Tree) : Nat → Tree
 | 0 => a
 | i+1 => outer (rounds a i)
theorem outerFair (a : Tree) : Fair (rounds a) := by
 refine ⟨fun _ => outerPath _,fun i => ⟨i,Nat.le_refl _,?_⟩⟩
 by_cases h : 3 ≤ ar (rounds a i)
 · exact .inr (outerProgress _ h)
 · exact .inl (inactive _ (by omega)).1
theorem parallel (T : Tape.TM n) (q : Fin n) (x y : List Bool) :
 let u := seed T q x
 LogProof.Result T (Contract.input q (ReadoutH.frame x)) y ↔
 ∃ j, ∀ k, j ≤ k → On (rounds u k) ∧ Durable.read (rounds u k) = y :=
 fair T q x y _ rfl (outerFair _)
theorem roundBound (h : Cert u R) (p : Path u a) (g : Within a n) :
 On (rounds a n) := by
 induction n generalizing a with
 | zero =>
   obtain ⟨k,t,l,e,z⟩ := g
   obtain rfl : k=0 := by omega
   simp [orbit] at e; subst t; exact z
 | succ n ih =>
   have eq (a : Tree) (n : Nat) : rounds a (n+1) = rounds (outer a) n := by
     induction n with
     | zero => rfl
     | succ n ih => rw [rounds,ih]; rfl
   rw [eq]
   apply ih (p.trans (outerPath a))
   by_cases f : On a
   · exact now (persist h p f (outerPath a)).1 _
   obtain ⟨_,e,_⟩ := expose g f
   have b : 3 ≤ ar a := by
     apply Nat.le_of_not_gt; intro k
     rw [(inactive a k).1] at e; contradiction
   exact gain h p g (outerProgress _ b)
#print axioms parallel
#print axioms roundBound
end Beacon
