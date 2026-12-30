import RelayHorizon

/- The second coordinate computes the lower-level value of the exact
   marked successor, so repeated queries never inspect a concrete stack. -/
namespace Relay.Horizon
open Bare Bare.Tree
open Tagged (Term stack step push)
open Tagged.Term
open Inverse (Phase out phases)
open Column (product both)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α : Type} {f : α → α → α} {A : Tree → α} {j : Nat}

theorem suffix (f : α → α → α) (A : Tree → α) (j : Nat) (t : Term) (s : List Term) :
    feed (join f j) (profile f A j) (.done (profile f A j t)) s=
      .done (profile f A j (push t s)) := by
  induction s generalizing t with
  | nil => rfl
  | cons a s ih =>
    change feed (join f j) (profile f A j) (.done (join f j (profile f A j t) (profile f A j a))) s=_
    rw [freshJoin]
    exact ih (fresh t a)

theorem fed (f : α → α → α) (A : Tree → α) (j : Nat) (a b x : Term) (s : List Term) :
    feed (join f j) (profile f A j) .none (a::b::x::s)=
      .done (profile f A j (push (fresh (fresh a x) (fresh b x)) s)) := by
  change feed (join f j) (profile f A j) (.done (join f j
    (join f j (profile f A j a) (profile f A j x))
    (join f j (profile f A j b) (profile f A j x)))) s=_
  rw [freshJoin,freshJoin,freshJoin,suffix]

theorem next (f : α → α → α) (A : Tree → α) (j : Nat) (t : Term) :
    out (profile f A (j+1) t).2=(step t).map (profile f A j) := by
  rw [profile,step]
  dsimp only
  generalize stack t=l
  cases l with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons x s => rw [fed];rfl

def space (l : List α) : (j : Nat) → List (Layer α j)
 | 0 => l
 | j+1 => product Prod.mk (space l j) (phases (space l j))

theorem input {l : List α} (g : ∀ t,profile f A j t∈space l j) (s : List Term) :
    feed (join f j) (profile f A j) .none s∈phases (space l j) := by
  cases s with
  | nil => exact List.Mem.head _
  | cons a s =>
    apply List.mem_cons_of_mem
    cases s with
    | nil =>
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (List.mem_map.mpr ⟨_,g a,rfl⟩))))
    | cons b s =>
      cases s with
      | nil =>
        exact List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (both Phase.two (g a) (g b)))))
      | cons x s =>
        rw [fed]
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,g _,rfl⟩))

theorem finite {l : List α} (h : ∀ t,eval f A t∈l) (j : Nat) :
    ∀ t,profile f A j t∈space l j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro t
    rw [profile,space]
    exact both Prod.mk (ih t) (input ih _)

#print axioms Relay.Horizon.suffix
#print axioms Relay.Horizon.fed
#print axioms Relay.Horizon.next
#print axioms Relay.Horizon.input
#print axioms Relay.Horizon.finite
end Relay.Horizon
