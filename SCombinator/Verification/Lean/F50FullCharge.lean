import F50EndCost

/- Uniform lower bound for every signal of a serialized, well-formed file.
   The payload z is the physical tape input, not its decoded length. -/
namespace Fixed50.FullCharge
open Bare Relay Physical
open Fixed50.Price (amount added gain Journey)
open Fixed50.TurnCost (extra overhead waste)
open Fixed50.EndCost (bill signal)
open Fixed50.Surcharge (ones)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {i j n : Nat} {js : List Nat} {z : Word}

theorem cons (h i : Nat) (js : List Nat) :
    bill h (i::js) = 26+28*h+extra i + bill (added i+h) js := by
  simp only [bill,Price.unfoldCost,overhead,List.map_cons,List.sum_cons]
  omega

theorem append (h : Nat) (a b : List Nat) :
    bill h (a++b) = bill h a + bill (gain a+h) b := by
  induction a generalizing h with
  | nil => simp [gain,bill,amount,Price.residence,overhead]
  | cons i a ih =>
    have d : gain (i::a) + h = gain a + (added i + h) := by
      simp only [gain,List.map_cons,List.sum_cons]
      omega
    rw [List.cons_append,cons,cons,ih,d]
    omega

theorem fixed (g : step s = some (j,u)) : 55 ≤ extra j := by
  obtain ⟨a,b,t,e,r,d,_,_,_,_,rfl,_⟩ := Fixed50.first g
  rw [TurnCost.found d,Potential.extra]
  omega

theorem minimum (h : Nat) (g : Journey s js u) :
    js.length*(81+28*h) ≤ bill h js := by
  induction g generalizing h with
  | nil => simp
  | @cons s v u j l f _ ih =>
    have p := fixed f
    have q := ih (added j + h)
    have t := Nat.mul_le_mul_left l.length
      (show 81+28*h ≤ 81+28*(added j+h) by omega)
    rw [List.length_cons,Nat.succ_mul,cons]
    omega

theorem afterLoad (p z : Word) :
    gain (preamble p) + Price.depth (channel p z) = 681 + 368*p.length + 10*z.length := by
  rw [Price.growth,Price.depth,lengthChannel]
  omega

theorem loading (p z : Word) :
    bill (Price.depth (channel p z)) (preamble p) =
      (p.length+1)*(27016+10332*p.length+560*z.length) +
      (2420 + 12932*p.length + 4274*ones p + extra 50) := by
  rw [bill,Price.formula,Surcharge.formula]

def lower (p z : Word) :=
  13 + (p.length+1)*(27016+10332*p.length+560*z.length) +
    (2420 + 12932*p.length + 4274*ones p + 3251) +
    2*(81+28*(681+368*p.length+10*z.length)) + 2450

theorem valid (q : Fin n) (M : ROM.Machine n)
    (sig : signal (atInput q M z) i) : lower (file q M) z ≤ i := by
  obtain ⟨js,a,k,_,g,d⟩ := EndCost.paid q M sig
  rw [append,loading,afterLoad] at d
  let h := 681 + 368*(file q M).length + 10*z.length
  have t := Nat.le_trans (Nat.mul_le_mul_right (81+28*h) k) (minimum h g)
  have f := Surcharge.restore.2
  have w := Surcharge.stop
  unfold lower
  dsimp only [h] at t
  omega

theorem standard (q : Fin n) (T : Tape.TM n) (x : Word)
    (sig : signal (Result.tree (file q (Blocks.twin T)) x) i) :
    lower (file q (Blocks.twin T)) (Standard.input x) ≤ i :=
  valid q (Blocks.twin T) sig

#print axioms Fixed50.FullCharge.cons
#print axioms Fixed50.FullCharge.append
#print axioms Fixed50.FullCharge.fixed
#print axioms Fixed50.FullCharge.minimum
#print axioms Fixed50.FullCharge.afterLoad
#print axioms Fixed50.FullCharge.loading
#print axioms Fixed50.FullCharge.valid
#print axioms Fixed50.FullCharge.standard
end Fixed50.FullCharge
