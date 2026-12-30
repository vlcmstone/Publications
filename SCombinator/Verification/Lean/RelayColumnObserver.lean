import RelayColumnRange
import RelayColumnFinal

/- A bottom-up recognizer is finite on its reachable states. Its datatype
   may contain junk. The finite list gives an explicit common bound. -/
namespace Relay.Column
open Bare Bare.Tree
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α : Type}

def fold (s : α) (a : α → α → α) : Tree → α
 | S => s
 | app f x => a (fold s a f) (fold s a x)

structure Observer (α : Type) where
  start : α
  pair : α → α → α
  states : List α
  runOK : ∀ t, fold start pair t ∈ states

def Observer.run (d : Observer α) := fold d.start d.pair

def Recognized (p : Tree → Bool) :=
  ∃ (α : Type) (d : Observer α) (q : α → Bool), ∀ x, q (d.run x)=p x

theorem foldLayer (B j : Nat) (t : Tree) :
    fold (project B j S) (join B j) t=project B j t := by
  induction t with
  | S => rfl
  | app f x l r => rw [fold,l,r,joinOK]

def machine (B j : Nat) : Observer (Layer j) :=
  ⟨project B j S,join B j,support B j,by
     intro t
     rw [foldLayer]
     exact finiteLayer B j t⟩

theorem regularAt (B j : Nat) (q : Slice (Layer j) → Bool) :
    Recognized (fun t => q (window B j t)) :=
  ⟨_,machine B (j+1),fun x => q x.2,fun t =>
    congrArg (fun x : Layer (j+1) => q x.2) (foldLayer B (j+1) t)⟩

theorem regularNineteen (B : Nat) (q : Option EndView → Bool) :
    Recognized (fun t => q ((orbit t 18).bind (actual B))) := by
  have e : (fun t => q ((orbit t 18).bind (actual B))) =
      (fun t => q (endOfRun B (window B 18 t))) :=
    funext (fun t => congrArg q (lastThree B t).symm)
  rw [e]
  exact regularAt B 18 (fun x => q (endOfRun B x))

theorem regularLength :
    Recognized (fun t => (orbit t 19).isSome) := by
  have e : (fun t => (orbit t 19).isSome) =
      (fun t => (endOfRun 0 (window 0 18 t)).isSome) :=
    funext (fun t => (nineteenOK 0 t).symm)
  rw [e]
  exact regularAt 0 18 (fun x => (endOfRun 0 x).isSome)

#print axioms Relay.Column.foldLayer
#print axioms Relay.Column.regularAt
#print axioms Relay.Column.regularNineteen
#print axioms Relay.Column.regularLength
end Relay.Column
