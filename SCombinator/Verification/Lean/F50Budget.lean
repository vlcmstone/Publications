import F50Size
import RelayCacheRegular

/- The occurrence certificate already gives a fuel bound. Its terminal
   case uses zero steps. Count edges, so a separate positive charge
   for the final leaf of the descent is unnecessary. -/
namespace Fixed50.Budget
open Bare Bare.Tree Relay Free Contract
open Relay.Early (Clear Opened Ready Seek search searchMore)
open Relay.Tagged (Find History Allowed)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x y z : Tree} {d : Tagged.Term} {k j : Nat} {l : List Tree}

theorem levels (x : Tree) : Radius.height x = Physical.height x + 1 := by
  induction x with
  | S => rfl
  | app f a h g => rw [Radius.height,Physical.height,h,g];omega

theorem immediate (m : Opened x) (n : Nat) : search n x=some x := by
  have g : ¬ Clear x := Ready.stop (.inr (.inl m))
  unfold Clear Beacon.On at g
  cases n <;> rw [search,ite_eq_right g]

theorem combine (g : Clear x) (e : H x=some y) (h : search j y=some z) :
    search (j+1) x=some z := by
  unfold Clear Beacon.On at g
  rw [search,ite_eq_left g,e]
  exact h

theorem spent (h : History x k d) (p : search j (Tagged.erase d)=some y) :
    search (j+k) x=some y := by
  induction h generalizing j with
  | init => exact p
  | @next k d t f a e ih =>
    have g := ih (combine a (Tagged.stepUnder e) p)
    rw [show j+(k+1)=j+1+k by omega]
    exact g

theorem append (h : search k x=some y) (m : Opened y) (e : Allowed x l) :
    search k (chain x l)=some (chain y l) := by
  induction k generalizing x with
  | zero =>
    rw [search] at h
    split at h
    · contradiction
    · cases h
      exact immediate (Tagged.extendSeek (.stop (Ready.stop (.inr (.inl m)))) m e).2 _
  | succ k ih =>
    rw [search] at h
    split at h
    · rename_i c
      have g : Clear x := c
      have n : Beacon.flag ∉ l := e.2.resolve_left
        (fun f => Ready.stop (.inr (.inl f)) g)
      cases w : H x with
      | none => rw [w] at h; contradiction
      | some a =>
        rw [w,Option.bind_some] at h
        have u : Clear (chain x l) := by
          refine ⟨?_,?_⟩
          · rw [Tagged.along e.1]; exact g.1
          · rw [Tagged.on _ _ (Tagged.arity w)]
            exact fun q => q.elim g.2 n
        exact combine u (Growth.delta w l).1 (ih h ⟨e.1,.inr n⟩)
    · cases h
      exact immediate (Tagged.extendSeek (.stop (Ready.stop (.inr (.inl m)))) m e).2 _

theorem local_head_budget (h : Find x y) :
    search (19 * Physical.height x) x=some y := by
  induction h with
  | direct u => exact immediate u _
  | @resume x z d k _ b w p a f ih =>
    have g := append ih f.sound.2 a
    have q : search (19 * Physical.height (Tagged.anchor d)) (Tagged.erase d) =
        some (chain z (Tagged.tail d)) := by
      rw [Tagged.boundary]
      exact g
    apply searchMore (spent w q)
    have t := Radius.lower p
    rw [levels,levels] at t
    omega

theorem reveal (h : Find x y) : Radius.inspect x=y := by
  obtain ⟨a,b,t⟩ := h.sound.2
  have v := searchMore (local_head_budget h)
    (show 19 * Physical.height x ≤ 19 * Radius.height x by rw [levels];omega)
  simp [Radius.inspect,v,t]

theorem noFalseStop (h : Seek x y) (g : (Look.arms (Look.scan y).2)=none) :
    Radius.inspect x=x := Radius.stay h g

#print axioms Fixed50.Budget.levels
#print axioms Fixed50.Budget.immediate
#print axioms Fixed50.Budget.combine
#print axioms Fixed50.Budget.spent
#print axioms Fixed50.Budget.append
#print axioms Fixed50.Budget.local_head_budget
#print axioms Fixed50.Budget.reveal
#print axioms Fixed50.Budget.noFalseStop
end Fixed50.Budget
