import RelayColumnStep

/- The concrete H rule specializes the abstract change of horizon.
   The first argument supplies its own column, the copied third argument
   is inserted before the fresh application. -/
namespace Relay.Column
open Bare Bare.Tree Contract
open Markers (note)
set_option maxHeartbeats 1500000
variable {f g x a t : Tree} {d j B : Nat} {s : List Tree}

theorem head (h : args t []=f::g::x::s) :
    H t=some (chain (app (app f x) (app g x)) s) := by
  unfold H
  rw [h]
  rfl

theorem following (h : args t []=f::g::x::s) (e : H t=some a) :
    args a []=args f [] ++ x::app g x::s := by
  rw [head h] at e
  cases e
  rw [argsChain,List.append_nil]
  exact BinaryShell.argCat f [] _

def compact (k B : Nat) (t : Tree) := take note k B (args t [])

def contract (j B : Nat) (field : Tree → Slice Tree) (column : Slice Tree) :
    Option (Slice Tree) :=
  match column.front with
  | f::g::x::r => some (splice note j B (field f) x (app g x) r column.old)
  | _ => none

theorem one (t : Tree) (j B : Nat) :
    contract j B (compact (j+2) B) (compact (j+3) B t) =
       (H t).map (compact (j+2) B) := by
  cases u : H t with
  | none =>
    unfold H at u
    unfold compact
    generalize args t []=l at u ⊢
    cases l with
    | nil => rfl
    | cons f l =>
      cases l with
      | nil => rfl
      | cons g l => cases l <;> first | rfl | contradiction
  | some a =>
    have d : ∃ f g x s, args t []=f::g::x::s := by
      unfold H at u
      generalize args t []=l at u ⊢
      cases l with
      | nil => contradiction
      | cons f l =>
        cases l with
        | nil => contradiction
        | cons g l =>
          cases l with
          | nil => contradiction
          | cons x s => exact ⟨_,_,_,_,rfl⟩
    obtain ⟨f,g,x,s,h⟩ := d
    rw [Option.map_some]
    unfold compact
    rw [h,following h u,fields]
    exact congrArg some (exactStep note j B (args f []) x (app g x) s)

theorem nineteen (t : Tree) (B : Nat) :
    contract 18 B (compact 20 B) (compact 21 B t) =
       (H t).map (compact 20 B) := one t 18 B

#print axioms Relay.Column.following
#print axioms Relay.Column.one
#print axioms Relay.Column.nineteen
end Relay.Column
