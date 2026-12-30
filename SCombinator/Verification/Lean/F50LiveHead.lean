import RelayFibre

/- A live head keeps every external argument unchanged. This fact
   applies equally to the bare clock and a free reduct of that clock. -/
namespace Fixed50.LiveHead
open Bare Relay
open Contract (chain)
open Relay.Fibre (Live)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {a b c v : Tree} {i j : Nat} {r : List Tree}

theorem shift (e : orbit a i = some v) (j : Nat) :
    orbit a (i+j) = orbit v j := by
  induction j with
  | zero => exact e
  | succ k ih => rewrite [Nat.add_succ,orbit,ih]; rfl

theorem suffix (h : Live v) (e : orbit v j = some b) (r : List Tree) :
    orbit (chain v r) j = some (chain b r) := by
  induction j generalizing b with
  | zero =>
    have d : v = b := Option.some.inj e
    subst b
    rfl
  | succ k ih =>
    obtain ⟨u,m⟩ := h k
    rw [orbit,m] at e
    have tick : H u = some b := e
    rw [orbit,ih (b:=u) m]
    exact (Growth.delta tick r).1

theorem together (h : Live v) (e : orbit a i = some (chain v r)) (f : orbit v j = some b) :
    orbit a (i+j) = some (chain b r) ∧ LeftmostH.iter a (i+j) = some (chain b r) := by
  have g := (shift e j).trans (suffix h f r)
  have w := ((h.down (Free.path f)).extra r).wide
  exact ⟨g,(LeftmostH.atTime _ _ _ w).mp g⟩

theorem third (h : Live v) (f : orbit v j = some b) (r : List Tree) :
    Growth.third (chain b r) = Growth.third b := by
  obtain ⟨u,e,_⟩ := LeftmostH.active b (h.down (Free.path f)).wide
  exact (Growth.delta e r).2.1

#print axioms Fixed50.LiveHead.shift
#print axioms Fixed50.LiveHead.suffix
#print axioms Fixed50.LiveHead.together
#print axioms Fixed50.LiveHead.third
end Fixed50.LiveHead
