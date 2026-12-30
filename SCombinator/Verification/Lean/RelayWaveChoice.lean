import RelayInterleaved
import RelayInnerFailure

/- For any finite depth, one bound suffices for both views, for every
   finite interleaving. The general maximal policy has the opposite
   behavior on the very same seed and at every positive depth. -/
namespace Relay.Interleaved
open Fibre (Live)
open Beacon (rounds outer outerPath)
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}


open Forest (observe seed Request Mask)
open Focus (W)
open InnerAudit (Through)

theorem realize (x : Tree) (n : Nat) : Across n x (rounds x n) := by
  induction n generalizing x with
  | zero => exact .free (.nil _)
  | succ n ih =>
    rw [Nat.add_comm n 1,Schedule.add,Nat.add_comm 1 n]
    exact .more (.nil _) (ih _)

theorem uniform (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits)
    {P : Mask} (h : Request P) :
    ∃ k, ∀ j ≥ k, ∀ y, Across j (seed v p M w) y →
      ∀ s, P s=true → observe n y s=Forest.source M s (Contract.input p w) ∧
        W n y s=Forest.source M s (Contract.input p w) := by
  obtain ⟨l,r,g⟩ := Forest.shapes h
  obtain ⟨t,⟨k,d⟩,b⟩ := tree (Canopy.certified v) p M (Blocks.trailer p) w l r
  have f : Forest.Form v p M w P t := ⟨d.1,l,r,g,b⟩
  refine ⟨k,?_⟩
  intro j u y a s z
  have e := Fibre.ready f z ((d.wait u).2 _ a)
  exact ⟨e,Focus.retained a.path s e⟩

theorem finiteDepth (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (m : Nat) :
    ∃ k, ∀ j ≥ k, ∀ y, Across j (seed v p M w) y →
      ∀ s : Bits, s.length≤m → observe n y s=Forest.source M s (Contract.input p w) ∧
        W n y s=Forest.source M s (Contract.input p w) := by
  obtain ⟨k,h⟩ := uniform v p M w (Fibre.bound m)
  exact ⟨k,fun _ e _ p _ j => h _ e _ p _ (decide_eq_true j)⟩

theorem separation (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (i : Bool) :
    let x := seed v p M w
    let d := Report.action M i (Contract.input p w)
    ∃ k, ∀ j ≥ k,
      (∀ y, Across j x y → observe n y [i]=some d ∧ W n y [i]=some d) ∧
      (∃ y, Across j x y ∧ Through j x y) ∧
      (∃ z, Through j x z ∧ observe n z [i]=none ∧ W n z [i]=none ∧ ¬Across j x z) := by
  intro x d
  obtain ⟨k,h⟩ := finiteDepth v p M w 1
  refine ⟨k,?_⟩
  intro j e
  have f : ∀ y, Across j x y → observe n y [i]=some d ∧ W n y [i]=some d := by
    intro y a
    obtain ⟨b,c⟩ := h j e y a [i] (le_refl _)
    have r := (InnerAudit.child v p M w i).1
    exact ⟨b.trans r,c.trans r⟩
  obtain ⟨t,_,_,_,a,b⟩ := InnerAudit.blind v p M w j
  have r := b [i] (by simp)
  refine ⟨f,⟨_,realize x j,(realize x j).through⟩,_,t,r,by rw [a,r],?_⟩
  intro g
  have c := (f _ g).1
  rw [r] at c
  contradiction

#print axioms Relay.Interleaved.realize
#print axioms Relay.Interleaved.uniform
#print axioms Relay.Interleaved.finiteDepth
#print axioms Relay.Interleaved.separation
end Relay.Interleaved
