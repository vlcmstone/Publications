import F50LeafBound
import F50SameAnswer

/- Fixed table, one physical tree, both cells filters and a bound on the
   actual common validation index. The time bound is never fed to a reader. -/
namespace Fixed50.TimedRoot
open Bare Relay Physical
open Nat.Partrec (Code)
open Growth (leaves)
open Fixed50.Result (tree)
open Fixed50.Index (interpreter frame)
open Fixed50.LeafBound (Account debt)
open Fixed50.Observable (bits bitAt state Event)
open Fixed50.Surcharge (ones)
open Fixed50.FullCharge (lower)
open Fixed50.SameAnswer (MatchAt)
open Fixed50.WordRoot (Program)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def mass (p x : Word) := 657515 + 324*(channel p (Standard.input x)).length
structure Run (p x : Word) (r : Part Word) : Prop where
  same : MatchAt (tree p x) r
  initial : leaves (tree p x) = mass p x
  limit : ∀ y j, Event (tree p x) y j →
    let a := tree p x
    let m := lower p (Standard.input x)
    m ≤ j ∧ mass p x + 2*m ≤ leaves (state a j) + ones (bits a j) ∧
    leaves (state a (j+1)) = leaves (state a j) ∧ bitAt a j = false ∧
    ∀ k, Account a k (debt j k)
  divergent : (¬ ∃ y, y ∈ r) → Observable.Never (tree p x) ∧ ∀ k, Account (tree p x) k 0

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {f : Word →. Word}

theorem run (s : Program q T f) (x : Word) :
    Run (file q (Blocks.twin T)) x (f x) := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  have c := SameAnswer.simultaneous s x
  have init : leaves a = mass p x := LeafBound.atSeed _
  refine ⟨c,init,?_,?_⟩
  · intro y j h
    have e := (Observable.readAt _ _).mp (h.2.1 j (Nat.le_refl j)).1
    have sig : EndCost.signal a j :=
      ⟨_,Or.inl (Observable.trajectory c.live j).1,e.1⟩
    have b : lower p (Standard.input x) ≤ j := FullCharge.standard q T x sig
    obtain ⟨d,k,u⟩ := LeafBound.validation c.live h
    have g : mass p x + 2*lower p (Standard.input x) ≤
        leaves (state a j) + ones (bits a j) := by
      rw [← init]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 b) _) d
    exact ⟨b,g,k,u,LeafBound.success c.live h⟩
  · intro h
    have e := (s.decoded x).divergence h
    exact ⟨e,LeafBound.divergent c.live e⟩

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (fun c x => Syntax.code (tree p (frame c x))) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, Run p (frame c x) (f x) := by
  obtain ⟨n,T,q,s,g,_,_⟩ := SameAnswer.fixed
  let p := file q (Blocks.twin T)
  refine ⟨n,T,q,s,g,?_⟩
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    refine ⟨c,fun x => ?_⟩
    rw [← e x]
    exact run s (frame c x)
  · rintro ⟨c,h⟩
    apply WordRoot.reverse (p:=p) (c:=c)
    intro x y
    rw [← (h x).same.early]
    exact Measured.graph _ _

end

#print axioms Fixed50.TimedRoot.run
#print axioms Fixed50.TimedRoot.fixed
end Fixed50.TimedRoot
