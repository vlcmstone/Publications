import RelayTaggedFresh

/- A trace includes exactly the strict prefix before its destination.
   Every node in that prefix must pass the real first-observation test. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term
open Early (Kept Clear Opened Seek)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {r x y : Tree} {d t u : Term} {v : Version} {k j : Nat}

inductive History (r : Tree) : Nat → Term → Prop
 | init : History r 0 (old r)
 | next {k : Nat} {d t : Term} : History r k d → Clear (erase d) → step d=some t → History r (k+1) t

theorem History.exec (h : History r k t) : run r k=some t := by
  induction h with
  | init => rfl
  | next _ _ e ih => rw [run,ih];exact e

theorem History.path (h : History r k t) : Path r (erase t) := Free.path (runOK h.exec)

theorem History.seek (h : History r k t) (u : Seek (erase t) y) : Seek r y := by
  induction h with
  | init => exact u
  | next _ a e ih => exact ih (.more a (stepUnder e) u)

theorem History.guard (h : History r k t) (v' : Kept v r) (p : 0<k)
    (u : Acceptable (erase t)) : Guard r t := by
  induction h with
  | init => omega
  | @next k d t f a e ih =>
    apply stepGuard _ (v'.down f.path) a e u
    cases k with
    | zero => cases f;exact start _
    | succ k => exact (ih (by omega) (.inl a.1)).inner

theorem earlier (e : run r k=some t) (q : Seek r y) :
    History r k t ∧ Seek (erase t) y ∨
    ∃ j d,j<k ∧ History r j d ∧ erase d=y := by
  induction k generalizing t with
  | zero => cases e;exact .inl ⟨.init,q⟩
  | succ k ih =>
    rw [run] at e
    cases f : run r k with
    | none => rw [f] at e;contradiction
    | some a =>
      rw [f,Option.bind_some] at e
      rcases ih f with ⟨h,s⟩|⟨j,d,b,g,u⟩
      · cases s with
        | stop => exact .inr ⟨_,_,Nat.lt_succ_self k,h,rfl⟩
        | more c g u =>
          rw [stepUnder e] at g
          cases g
          exact .inl ⟨.next h c e,u⟩
      · exact .inr ⟨j,d,by omega,g,u⟩

#print axioms Relay.Tagged.History.exec
#print axioms Relay.Tagged.History.path
#print axioms Relay.Tagged.History.seek
#print axioms Relay.Tagged.History.guard
#print axioms Relay.Tagged.earlier
end Relay.Tagged
