import RelayBudgets
import RelayLimit

/- For each finite request one common budget works for every free
   prelude, and arbitrary free rewriting is safe after the budget. -/
namespace Relay.Schedule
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

theorem boundForm (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits)
    {P : Mask} (h : Request P) :
    ∃ t k, Forest.Form v p M w P t ∧
      ∀ x, Path (seed v p M w) x → Path t (rounds x k) := by
  obtain ⟨l,r,g⟩ := Forest.shapes h
  obtain ⟨t,⟨k,d⟩,b⟩ := tree (Canopy.certified v) p M (Blocks.trailer p) w l r
  exact ⟨t,k,⟨d.1,l,r,g,b⟩,d.2⟩

theorem uniform (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits)
    {P : Mask} (h : Request P) :
    ∃ k, ∀ x, Path (seed v p M w) x → ∀ j, k≤j → ∀ y, Path (rounds x j) y →
      ∀ s, P s=true → observe n y s=Forest.source M s (Contract.input p w) := by
  obtain ⟨_,k,d,f⟩ := boundForm v p M w h
  exact ⟨k,fun x a _ e _ b _ g => Fibre.ready d g (((f x a).trans (steps x e)).trans b)⟩

theorem finiteDepth (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (m : Nat) :
    ∃ k, ∀ x, Path (seed v p M w) x → ∀ j, k≤j → ∀ y, Path (rounds x j) y →
      ∀ s : Bits, s.length≤m → observe n y s=Forest.source M s (Contract.input p w) := by
  obtain ⟨k,h⟩ := uniform v p M w (Fibre.bound m)
  exact ⟨k,fun _ p _ j _ d _ s => h _ p _ j _ d _ (decide_eq_true s)⟩

theorem iffLimit (f : Path (seed v p M w) x) (s : Bits) (e : Option (Look.Label n)) :
    Forest.source M s (Contract.input p w)=e ↔
      ∀ i, ∃ j, i≤j ∧ observe n (rounds x j) s=e := by
  obtain ⟨k,h⟩ := finiteDepth v p M w s.length
  constructor
  · intro a i
    exact ⟨max i k,Nat.le_max_left _ _,(h _ f _ (Nat.le_max_right _ _) _ (.nil _) s le_rfl).trans a⟩
  · intro a
    obtain ⟨j,l,b⟩ := a k
    exact (h _ f j l _ (.nil _) s le_rfl).symm.trans b

#print axioms Relay.Schedule.boundForm
#print axioms Relay.Schedule.uniform
#print axioms Relay.Schedule.finiteDepth
#print axioms Relay.Schedule.iffLimit
end Relay.Schedule
