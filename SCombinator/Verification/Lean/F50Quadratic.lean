import F50FullCharge
import F50LastLane

/- The growing ledger costs at least 1106 k² contractions on k
   successful turns, even without the explicit cost of the loader.
   The parameter h measures the initial depth in excess of three. -/
namespace Fixed50.Quadratic
open Bare Relay Physical
open Fixed50.Price (Journey gain depth added)
open Fixed50.EndCost (bill signal)
open Fixed50.TurnCost (extra waste)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {s u : Config} {js : List Nat} {n i k : Nat} {p z : Word}

def charge (h k : Nat) := 1106*(k*k) + (7+28*h)*k

theorem next (a v h k : Nat) (m : 79 ≤ a) (l : 1003 ≤ v) :
    charge h (k+1) ≤ 26+28*(h+3)+v+charge (a+h) k := by
  have g := Nat.mul_le_mul_right k m
  simp only [charge,Nat.add_mul,Nat.mul_add,Nat.mul_succ,Nat.succ_mul,
    Nat.mul_assoc]
  omega

theorem mono (h : Nat) (f : i ≤ k) : charge h i ≤ charge h k :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul f f)) (Nat.mul_le_mul_left _ f)

theorem path (h : Nat) (g : Journey s js u) :
    79*js.length ≤ gain js ∧
    u.out.length ≤ s.out.length + js.length ∧
    charge h js.length ≤ bill (h+3) js := by
  induction g generalizing h with
  | nil => simp [gain,charge]
  | @cons s v u j l f _ ih =>
    obtain ⟨a,b,c⟩ := LastLane.hit f
    obtain ⟨x,y,t⟩ := ih (added j+h)
    have z := next _ _ h l.length a b
    rw [List.length_cons,FullCharge.cons,← Nat.add_assoc (added j) h 3]
    have w : gain (j::l) = added j + gain l := by simp [gain]
    rw [w]
    refine ⟨by omega,by omega,?_⟩
    exact Nat.le_trans z (Nat.add_le_add_left t _)

def reserve (p z : Word) := 678 + 368*p.length + 10*z.length
def fixed (p z : Word) :=
  13 + (p.length+1)*(27016+10332*p.length+560*z.length) +
    (2420 + 12932*p.length + 4274*Surcharge.ones p + 3251) + 2450

theorem invoice {a : Rows.State} (g : Journey (scan p z) js (.run a))
    (d : a.pc = Rows.Pc.stop) (f : signal (seed (channel p z)) i) :
    fixed p z + charge (reserve p z) js.length ≤ i ∧
      79*js.length ≤ gain js ∧ a.out.length ≤ js.length := by
  have h := EndCost.close (ExactMemory.join (Price.quiet (loading p z).1) g) d f
  rw [FullCharge.append,FullCharge.loading,FullCharge.afterLoad] at h
  have o : 681 + 368*p.length + 10*z.length = reserve p z + 3 := by
    unfold reserve
    omega
  rw [o] at h
  obtain ⟨a₁,a₂,a₃⟩ := path (reserve p z) g
  have j := Surcharge.restore.2
  have m := Surcharge.stop
  change a.out.length ≤ 0 + js.length at a₂
  unfold fixed
  exact ⟨by omega,a₁,by omega⟩

theorem source (q : Fin n) (M : ROM.Machine n) {w : Word}
    (h : LogProof.Result (M false) (Contract.input q z) w)
    (f : signal (atInput q M z) i) :
    let p := file q M
    ∃ (js : List Nat) (a : Rows.State),
      Journey (scan p z) js (.run a) ∧ a.pc = Rows.Pc.stop ∧ a.out = w ∧
      2 ≤ js.length ∧ w.length ≤ js.length ∧ 79*js.length ≤ gain js ∧
      fixed p z + charge (reserve p z) js.length ≤ i := by
  obtain ⟨js,b,l,d,r,t⟩ := EndCost.report ((Cycle.graph q M [] z w).mp h)
  have tail : Journey (scan (file q M) z) js (.run b) := t
  obtain ⟨a,c,j⟩ := invoice tail d f
  exact ⟨js,b,tail,d,r,l,r ▸ j,c,a⟩

#print axioms Fixed50.Quadratic.next
#print axioms Fixed50.Quadratic.mono
#print axioms Fixed50.Quadratic.path
#print axioms Fixed50.Quadratic.invoice
#print axioms Fixed50.Quadratic.source
end Fixed50.Quadratic
