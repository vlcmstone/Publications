import RelayShortSelect
import RelayColumnObserver

/- The explicit finite support only bounds reachable states. The binary
   transition never constructs this enumeration. -/
namespace Relay.ShortHeader
open Bare Bare.Tree Column
open ShapeCode (clip)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def merge (d : Nat) (x y : Tree) := clip d (app x y)
theorem pair (d : Nat) (x y : Tree) :
    merge d (clip d x) (clip d y)=clip d (app x y) := by
  cases d with
  | zero => rfl
  | succ k =>
    rw [merge,clip,ShapeCode.clipClip (Nat.le_succ k),ShapeCode.clipClip (Nat.le_succ k)]
    rfl

theorem clipFold (d : Nat) (x : Tree) : fold S (merge d) x=clip d x := by
  induction x with
  | S => exact (keepS d).symm
  | app a b l r => rw [fold,l,r,pair]

def bounded (d : Nat) : Observer Tree :=
  ⟨S,merge d,shapes d,fun t => (clipFold d t).symm ▸ shape d t⟩

theorem regular (n : Nat) (q : Option (Version × Nat) → Bool) :
    Recognized (fun t => q (observe n t)) :=
  ⟨_,bounded (bound n+5),fun x => q (read n x),fun t =>
    congrArg (fun x => q (read n x)) (clipFold (bound n+5) t)⟩

#print axioms Relay.ShortHeader.pair
#print axioms Relay.ShortHeader.clipFold
#print axioms Relay.ShortHeader.regular
end Relay.ShortHeader
