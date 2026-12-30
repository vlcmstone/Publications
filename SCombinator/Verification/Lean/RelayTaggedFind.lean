import RelayTaggedExtra

/- A successful local certificate. At most 19 steps precede each query
   to the original subtree. No appeal is made to an equal-shaped copy. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term
open Early (Kept Clear Opened Seek)
open Look (scan arms)
open Fibre (Live)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x y z a b : Tree} {d : Term} {l s : List Tree} {k : Nat} {v : Version}

def tail (t : Term) := (outside t).map erase

inductive Find : Tree → Tree → Prop
 | direct {x : Tree} : Opened x → Find x x
 | resume {x z : Tree} {d : Term} {k : Nat} :
     0<k → k≤19 → History x k d → Intact.Proper x (anchor d) →
     Allowed (anchor d) (tail d) → Find (anchor d) z → Find x (chain z (tail d))

theorem Find.sound (f : Find x y) : Seek x y ∧ Opened y := by
  induction f with
  | direct u => exact ⟨.stop (Early.Ready.stop (.inr (.inl u))),u⟩
  | @resume x z d k _ _ g _ a _ ih =>
    obtain ⟨j,o⟩ := extendSeek ih.1 ih.2 a
    refine ⟨g.seek ?_,o⟩
    rw [boundary]
    exact j

theorem reached (e : History x k d) (q : Kept v x) (g : Clear x)
    (m : Opened (erase d)) (b : k≤19) : Find x (erase d) := by
  have p : 0<k := by
    cases k with
    | zero =>
      cases e
      exact (Early.Ready.stop (.inr (.inl m)) g).elim
    | succ k => omega
  have j := e.guard q p (.inr m)
  have f : Opened (anchor d) := by rw [Opened,hidden j] at m;exact m
  rw [boundary]
  exact .resume p b e j.head ⟨j.off,.inl f⟩ (.direct f)

theorem arrived (e : History x k d) (q : Kept v x) (p : 0<k)
    (s : Seek (erase d) y) (m : Opened y) :
    Guard x d := by
  apply e.guard q p
  cases s with
  | stop => exact .inr m
  | more a => exact .inl a.1

theorem anchoredStep (e : History x k d) (q : Kept v x) (p : 0<k)
    (s : Seek (erase d) y) (m : Opened y) (g : Live (anchor d)) :
    Kept v (anchor d) ∧ Allowed (anchor d) (tail d) ∧
    ∃ t, Seek (anchor d) t ∧ Opened t ∧ y=chain t (tail d) := by
  have h := arrived e q p s m
  have z := q.down e.path
  rw [boundary] at z s
  exact ⟨baseKept z,recoverSeek s m h.off g⟩

#print axioms Relay.Tagged.Find.sound
#print axioms Relay.Tagged.reached
#print axioms Relay.Tagged.arrived
#print axioms Relay.Tagged.anchoredStep
end Relay.Tagged
