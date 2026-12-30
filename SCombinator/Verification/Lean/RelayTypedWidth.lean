import RelayTyped

/- Size of the syntactic adaptation, in Mathlib's actual encoding.
   Its index can be large. Its number of digits grows only linearly. -/
namespace Relay.Typed
open Nat.Partrec (Code)
open Encodable (encode)
set_option maxHeartbeats 1500000
def span (c : Code) := (encode c+1).log2

theorem compIndex (c d : Code) :
    encode (Code.comp c d)+1=4*Nat.pair (encode c) (encode d)+7 := by
  simp only [Code.encodeCode_eq,Code.encodeCode]
  omega

theorem composed (c d : Code) :
    span (.comp c d) ≤ 2*max (span c) (span d) + 4 := by
  let k := max (span c) (span d)
  let a := 2^(k+1)
  have f : encode c+1<a := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ (Nat.le_max_left _ _)))
  have g : encode d+1<a := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ (Nat.le_max_right _ _)))
  have h := Nat.pair_lt_max_add_one_sq (encode c) (encode d)
  have b : Nat.pair (encode c) (encode d) < a^2 :=
    Nat.lt_of_lt_of_le h (Nat.pow_le_pow_left (by omega) _)
  have q : 2^(2*k+4+1)=a^2*8 := by
    rw [show 2*k+4+1=(k+1)*2+3 by omega,Nat.pow_add,Nat.pow_mul]
  change (encode (Code.comp c d)+1).log2 ≤ 2*k+4
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (by omega),q,compIndex]
  omega

theorem adaptedWidth (c : Code) :
    span (adapt c) ≤ 4*max (span c) (span previous)+12 := by
  have a := composed c previous
  have b := composed .succ (.comp c previous)
  have e : span .succ = 1 := by rfl
  unfold adapt
  omega

#print axioms Relay.Typed.compIndex
#print axioms Relay.Typed.composed
#print axioms Relay.Typed.adaptedWidth
end Relay.Typed
