import F50InitialCode
import F50AgreementAfter
import F50ReceiptLimit

/- Exact data separation on the same table. An observer starting at
   the first signalled state does not see the answer in any subsequent
   head increments, even with access to the full duplicated terms. -/
namespace Fixed50.ClockBarrier
open Bare Relay
open OutputGuard (J)
open Fixed50.Result (tree)
open Fixed50.Observable (state bits Event)
open Fixed50.TailLaw (jump stream duplicate)
open Fixed50.Loose (table)
open Fixed50.Receipt (First)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

def sameTail (a : Tree) (i : Nat) :=
  (stream a i,duplicate a i)
def common := (jump J,duplicate J 0)

theorem identity (x : Word) :
    let a := tree table x
    ∃ k t, First a k t ∧ Event a x k ∧ sameTail a k = common ∧
      ∀ j, Observable.read (state a (k+j)) = some x ∧
        Observable.decodeBits (bits a k ++ bits J j) = some x := by
  obtain ⟨k,t,h,_,_,_,g,_⟩ := ReceiptLimit.simultaneous x
  have r := ((ReceiptRoot.verified Ambiguity.program).2 x k t h).1
  have tail := AgreementAfter.terminal (p:=table) (x:=x) h r
  refine ⟨k,t,h,g,Prod.ext tail.jumps tail.arguments,fun j => ?_⟩
  rw [← tail.parity]
  have z := g.2.1 (k+j) (Nat.le_add_right k j)
  exact ⟨z.1,z.2.1⟩

theorem incomparable (x y : Word) (d : x ≠ y) :
    let a := tree table x
    let b := tree table y
    ∃ i j, Event a x i ∧ Event b y j ∧ sameTail a i = sameTail b j ∧
      (∀ u, bits a i ++ u ≠ bits b j) ∧ (∀ v, bits b j ++ v ≠ bits a i) := by
  obtain ⟨k,_,_,g,c,_⟩ := identity x
  obtain ⟨m,_,_,h,f,_⟩ := identity y
  exact ⟨k,m,g,h,c.trans f.symm,
    fun _ e => d (initialCode (Ambiguity.program.decoded y).active g h e).2.1,
    fun _ e => d (initialCode (Ambiguity.program.decoded x).active h g e).2.1.symm⟩

/-- The observer may also know the input length and the (constant)
    machine. No assumption of computability on the observer. -/
theorem impossible :
    ¬ ∃ D : Nat → ((Nat → Nat) × (Nat → Tree)) → Word, ∀ (x : Word) i t,
      First (tree table x) i t → D x.length (sameTail (tree table x) i) = x := by
  rintro ⟨D,s⟩
  obtain ⟨i,u,p,_,g,_⟩ := identity [false]
  obtain ⟨j,v,q,_,h,_⟩ := identity [true]
  have f := s [false] i u p
  have l := s [true] j v q
  rw [g] at f
  rw [h] at l
  have e : [false] = [true] := f.symm.trans l
  cases e

end

#print axioms Fixed50.ClockBarrier.identity
#print axioms Fixed50.ClockBarrier.incomparable
#print axioms Fixed50.ClockBarrier.impossible
end Fixed50.ClockBarrier
