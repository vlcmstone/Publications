import RelayCharges
import RelayPlacement

/- Test the second field of the actual redex at every open tick.
   In particular the discarded fields at the endpoint are not the test. -/
namespace Relay.Veil
open Bare Bare.Tree Contract Growth
open Debris (Params Cargo cargo Silent)
open Drive (Big)
open Placement (Initial)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable {x y z a b : Tree} {n m i : Nat} {v : Env} {f g : Form} {q : Rule}

inductive Closed : Tree → Tree → Prop where
  | fire (f g x : Tree) : (f=S ∨ ∀ j, g ≠ Boot.marker j) →
      Closed (app (app (app S f) g) x) (app (app f x) (app g x))
  | left {a b : Tree} (x : Tree) : Closed a b → Closed (app a x) (app b x)

theorem Closed.step (g : Closed x y) : LeftmostH.Step x y := by
  induction g with
  | fire => exact .here _ _ _
  | left _ _ ih => exact .left _ ih

def tiny : Form → Bool
  | .pair _ .atom (.pair _ (.pair _ .atom .atom) .atom) => true
  | _ => false
def localOK : Form → Bool
  | .pair _ (.pair _ .atom a) b => Drive.leaf a || Debris.noMark b || tiny b
  | _ => false
def check : Form → Bool
  | .pair m f x => match localStep 0 m f x with
    | some _ => localOK f
    | none => check f
  | _ => false
def quiet : Nat → Nat → Form → Bool
  | 0,_,_ => true
  | n+1,i,t => match tick i t with
    | some (s,_) => check t && quiet n (i+1) s
    | none => false

def audit (q : Rule) := quiet q.steps 1 (mark q.input)

def calls : List Rule := Table.rules.filter fun q => match q.watch with
  | .call => true
  | _ => false
theorem grid : calls.all audit=true := by rfl

#print axioms Relay.Veil.grid
end Relay.Veil
