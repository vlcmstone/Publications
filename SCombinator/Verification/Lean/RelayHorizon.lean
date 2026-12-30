import RelayInverseStep
import RelayTaggedSearch

/- A lifted algebra has one phase for each allowed head contraction.
   Its fresh transition composes terms. Its old values are provided
   separately and may therefore cache completed observations. -/
namespace Relay.Horizon
open Bare Bare.Tree
open Tagged (Term stack step push)
open Tagged.Term
open Inverse (Phase out)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α : Type}

def Layer (α : Type) : Nat → Type
 | 0 => α
 | j+1 => Layer α j × Phase (Layer α j)

def put (f : α → α → α) : Phase α → α → Phase α
 | .none,a => .one a
 | .one a,b => .two a b
 | .two a b,x => .done (f (f a x) (f b x))
 | .done a,x => .done (f a x)

def join (f : α → α → α) : (j : Nat) → Layer α j → Layer α j → Layer α j
 | 0 => f
 | j+1 => fun a b => (join f j a.1 b.1,put (join f j) a.2 b.1)

def read (α : Type) : (j : Nat) → Layer α j → α
 | 0,a => a
 | j+1,a => read α j a.1

def replace (v : α) : (j : Nat) → Layer α j → Layer α j
 | 0,_ => v
 | j+1,a => (replace v j a.1,a.2)

def single (v : α) : (j : Nat) → Layer α j
 | 0 => v
 | j+1 => (single v j,.none)

def eval (f : α → α → α) (A : Tree → α) : Term → α
 | old t => A t
 | fresh a b => f (eval f A a) (eval f A b)

def feed (f : α → α → α) (v : Term → α) (p : Phase α) (l : List Term) :=
  l.foldl (fun u x => put f u (v x)) p

def profile (f : α → α → α) (A : Tree → α) : (j : Nat) → Term → Layer α j
 | 0,t => eval f A t
 | j+1,t => (profile f A j t,feed (join f j) (profile f A j) .none (stack t))

variable {f : α → α → α} {A : Tree → α}

theorem top (f : α → α → α) (A : Tree → α) (j : Nat) (t : Term) :
    read α j (profile f A j t) = eval f A t := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem update (f : α → α → α) (A : Tree → α) (j : Nat) (x y : Term)
    (e : stack x=stack y) :
    replace (eval f A y) j (profile f A j x)=profile f A j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [replace]
    change (replace (eval f A y) j (profile f A j x),
      feed (join f j) (profile f A j) .none (stack x))=_
    rw [ih,e];rfl

theorem freshJoin (f : α → α → α) (A : Tree → α) (j : Nat) (a b : Term) :
    join f j (profile f A j a) (profile f A j b)=profile f A j (fresh a b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [profile,profile,profile,join,stack]
    unfold feed
    rw [List.foldl_append]
    simp only [ih,List.foldl_cons,List.foldl_nil]
    rfl

theorem oldJoin (f : α → α → α) (A : Tree → α) (j : Nat) (a b : Tree) :
    replace (A (app a b)) j (join f j (profile f A j (old a)) (profile f A j (old b))) =
      profile f A j (old (app a b)) := by
  rw [freshJoin]
  apply update f A j (fresh (old a) (old b)) (old (app a b))
  have g : args (app a b) []=args a []++[b] := BinaryShell.argCat a [] [b]
  rw [stack,stack,stack,g,List.map_append,List.map_singleton]

theorem atom (f : α → α → α) (A : Tree → α) (j : Nat) :
    single (A S) j=profile f A j (old S) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [single,ih];rfl

#print axioms Relay.Horizon.top
#print axioms Relay.Horizon.update
#print axioms Relay.Horizon.freshJoin
#print axioms Relay.Horizon.oldJoin
#print axioms Relay.Horizon.atom
end Relay.Horizon
