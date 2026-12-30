import RelayTaggedHistory

/- The consulting relation is decreasing even on malformed inputs.
   This argument does not assume the marker invariant of a seed. -/
namespace Relay.Tagged
open Bare Bare.Tree Term
open Intact (Proper)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {r : Tree} {d t : Term} {k : Nat} {s : List Term}

def Sub (r : Tree) : Term → Prop
 | old a => Proper r a
 | fresh a b => Sub r a ∧ Sub r b

def OldFields (r : Tree) (d : Term) := ∀ a∈stack d,Sub r a

theorem Guard.sub (p : Guard r t) : Sub r t := by
  induction t with
  | old => exact p
  | fresh a b l q =>
    rw [Guard] at p
    exact ⟨l p.1,q p.2.1⟩

theorem Sub.strict (h : Sub r d) : Proper r (anchor d) := by
  induction d with
  | old => exact h
  | fresh a b l _ =>
    rw [Sub] at h
    exact l h.1

theorem Sub.inside (h : Sub r d) : OldFields r d := by
  induction d with
  | old a =>
    intro u m
    obtain ⟨x,g,rfl⟩ := List.mem_map.mp m
    exact Intact.below (b:=a) (m:=[]) h (by simp) _ g
  | fresh a b i _ =>
    rw [Sub] at h
    intro x g
    rw [stack] at g
    rcases List.mem_append.mp g with k|k
    · exact i h.1 _ k
    · obtain rfl : x=b := List.mem_singleton.mp k
      exact h.2

theorem Sub.chain (h : Sub r d) (k : ∀ a∈s,Sub r a) : Sub r (push d s) := by
  induction s generalizing d with
  | nil => exact h
  | cons a m ih =>
    exact ih (d:=fresh d a) ⟨h,k _ (by simp)⟩ (fun _ z => k _ (List.mem_cons_of_mem _ z))

theorem consumed (g : OldFields r d) (e : step d=some t) : Sub r t := by
  unfold step at e
  unfold OldFields at g
  generalize stack d=l at g e
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil => contradiction
    | cons b l =>
      cases l with
      | nil => contradiction
      | cons x s =>
        cases e
        have ga := g a (by simp)
        have gb := g b (by simp)
        have gx := g x (by simp)
        have j : Sub r (fresh (fresh a x) (fresh b x)) := ⟨⟨ga,gx⟩,⟨gb,gx⟩⟩
        exact j.chain (fun t m => g t (by simp [m]))

theorem History.sub (h : History r k t) (p : 0<k) : Sub r t := by
  induction h with
  | init => omega
  | @next k d t f _ e ih =>
    apply consumed _ e
    cases k with
    | zero =>
      cases f
      exact fun _ u => (start r _ u).sub
    | succ k => exact (ih (by omega)).inside

#print axioms Relay.Tagged.Sub.strict
#print axioms Relay.Tagged.Sub.inside
#print axioms Relay.Tagged.consumed
#print axioms Relay.Tagged.History.sub
end Relay.Tagged
