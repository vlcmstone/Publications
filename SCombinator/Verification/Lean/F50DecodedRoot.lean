import F50Decoded
import F50Result

/- The numeric detector, physical word decoder and input encoding are
   fixed. There is no parity hypothesis anywhere in this graph. -/
namespace Fixed50.Nine
open Bare Relay
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

structure Correct (a : Tree) (r : Part Word) : Prop where
  head : ∀ y, y ∈ r ↔ seen orbit a y
  outer : ∀ y, y ∈ r ↔ seen LeftmostH.iter a y
  free : ∀ y, y ∈ r ↔ ∃ t, Free.Path a t ∧ reply t = some y
  persist : ∀ t y, Free.Path a t → reply t = some y →
    ∀ u, Free.Path t u → reply u = some y
  empty : (¬ ∃ y, y ∈ r) → ∀ u, Free.Path a u → reply u = none ∧ ¬BareEvent.flat u

theorem correct {p : Word} {f : Word →. Word}
    (h : ∀ x, JointGraph.Both (tree p x) (Result.literal f x)) (x : Word) :
    Correct (tree p x) (f x) := by
  have g : reports p f := fromLiteral (fun z w => ((h z).2 w).1.symm)
  refine ⟨g x,fun y => (g x y).trans (strategies _ _),?_,
    fun _ _ q e _ r => (stable (h x) q e r).1,?_⟩
  · intro y
    constructor
    · intro d
      obtain ⟨_,t,v,r⟩ := (g x y).mp d
      exact ⟨t,Free.path v,r⟩
    · rintro ⟨t,v,r⟩
      exact (stable (h x) v r (.nil _)).2
  · intro d u v
    obtain ⟨k,j⟩ := (Result.divergence (h x) d).1 u v
    exact ⟨ite_eq_right (mt (accept u).mp k),j⟩

theorem physical (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      ∀ x, Correct (tree p x) (f x) := by
  constructor
  · intro k
    obtain ⟨n,T,q,h⟩ := Result.forward k
    exact ⟨n,T,q,correct h⟩
  · rintro ⟨n,T,q,h⟩
    exact reverse (p:=file q (Blocks.twin T)) (fun x => (h x).head)

/-- Even when the existential program ranges over arbitrary bit strings,
    demanding the exact decoded graph is equivalent to Partrec on binary words. -/
theorem graph (f : Word →. Word) : Partrec f ↔ ∃ p, reports p f := by
  constructor
  · intro h
    obtain ⟨p,g⟩ := (Result.exactGraph f).mp h
    exact ⟨p,fromLiteral g⟩
  · rintro ⟨_,g⟩
    exact reverse g

end
#print axioms Fixed50.Nine.correct
#print axioms Fixed50.Nine.physical
#print axioms Fixed50.Nine.graph
end Fixed50.Nine
