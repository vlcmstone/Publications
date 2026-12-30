import RelayFaithful

/- Separate syntactic domain facts from the correctness of the labels.
   Every recursive descent uses a strictly smaller proper subtree. -/
namespace Relay.SignalPath
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live Span)
open Search (Bits)
open Look (scan arms spot)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}

open Look (walk Label)
open Growth (leaves positive)
variable {s : Bits} {label : Label n}

theorem smaller (g : (scan x).2=some y) : leaves y < leaves x := by
  induction x with
  | S => contradiction
  | app a b ih _ =>
    have h := positive b
    rw [leaves]
    rw [scan] at g
    cases t : Markers.note b with
    | none =>
      rw [t] at g
      have := ih g;omega
    | some i =>
      rw [t] at g
      by_cases k : i=8
      · simp [k] at g;subst a;omega
      · simp [k] at g;have := ih g;omega

theorem shrink (g : arms (scan x).2=some (a,b)) (i : Bool) :
    leaves (bif i then b else a) < leaves x := by
  unfold arms at g
  split at g
  · rename_i l r k
    split at g
    · cases g
      have h := smaller k
      rw [leaves] at h
      cases i <;> simp only [Bool.cond_true,Bool.cond_false] <;> omega
    · contradiction
  · contradiction

theorem depth (g : walk p s c x=some label) : s.length < leaves x := by
  induction s generalizing c x with
  | nil => exact positive x
  | cons i s ih =>
    rw [walk] at g
    cases t : arms (scan x).2 with
    | none => rw [t] at g;contradiction
    | some z =>
      obtain ⟨a,b⟩ := z
      have d := shrink t i
      rw [t] at g
      dsimp only at g
      rw [List.length_cons]
      split at g
      · contradiction
      · unfold Look.terminal at g
        split at g
        · subst s;exact Nat.lt_of_le_of_lt (positive _) d
        · contradiction
      · have h := ih g;omega

theorem ancestors {r : Bits} (g : walk p (s++r) c x=some label) :
    ∃ e, walk p s c x=some e := by
  induction s generalizing c x with
  | nil => exact ⟨_,rfl⟩
  | cons i s ih =>
    rw [List.cons_append,walk] at g
    rw [walk]
    cases t : arms (scan x).2 with
    | none => rw [t] at g;contradiction
    | some z =>
      obtain ⟨a,b⟩ := z
      rw [t] at g
      dsimp only at g ⊢
      cases k : spot p c (bif i then b else a) with
      | none => rw [k] at g;contradiction
      | some o =>
        rw [k] at g
        cases o with
        | inl w =>
          cases s with
          | nil => exact ⟨_,rfl⟩
          | cons => contradiction
        | inr d => exact ih g

#print axioms Relay.SignalPath.smaller
#print axioms Relay.SignalPath.shrink
#print axioms Relay.SignalPath.depth
#print axioms Relay.SignalPath.ancestors
end Relay.SignalPath
