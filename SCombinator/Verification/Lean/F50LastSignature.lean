import F50Billing
import F50Result

/- Read the duplication fields of the actual open rule, retaining their
   order and their full affine sizes before reduction modulo two. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def env (z : Tree) : Env := slots z S S S (program []) S S S
def term (z : Tree) :=
  app (Compile.probe (Compile.probeBits 2)) (K Input.A (Y (program []) z))

def affine : Form → Nat × Nat
  | .atom => (1,0)
  | .hole .x => (0,1)
  | .hole .q => (leaves (program []),0)
  | .hole _ => (1,0)
  | .pair _ x y =>
    let a := affine x
    let b := affine y
    (a.1+b.1,a.2+b.2)

def value (x : Nat) (a : Nat × Nat) := a.1 + a.2*x
theorem evaluate (z : Tree) (a : Form) :
    leaves (erase (env z) a) = value (leaves z) (affine a) := by
  induction a with
  | atom => simp [erase,affine,value,leaves]
  | hole j => cases j <;> simp [erase,env,slots,affine,value,leaves]
  | pair m a b ha hb =>
    rw [erase,leaves,ha,hb,affine]
    simp only [value,Nat.add_mul]
    omega

def coefficients : List (Nat × Nat) :=
  [(44,1),(44,1),(44,1),(47,1),(47,1),(50,1),(50,1),(50,1),
   (53,1),(53,1),(56,1),(56,1),(59,1),(59,1),(62,1),(62,1),
   (62,1),(64,1),(59,1),(64,1),(56,1),(64,1),(53,1),(64,1),
   (50,1),(64,1),(47,1),(64,1),(44,1),(64,1),(32,1),(40,1),
   (72,2),(64,1),(64,1),(64,1),(104,2),(104,2),(197,4),(64,1),
   (96,2),(96,2),(96,2),(98,2),(98,2),(98,2),(162,3),(162,3),
   (289,6),(98,2),(289,6),(289,6),(449,9),
   (3,1),(25,1),(28,2),(98,2),(98,2),(98,2),(123,3),(123,3),
   (221,6),(98,2),(101,3),(101,3),(103,3)]

theorem reflected :
    (play short.steps 1 (mark short.input)).map (fun p => p.2.map affine) =
      some coefficients := by rfl'
theorem bounds : coefficients.length=66 ∧
    coefficients.all (fun c => decide (2≤c.1))=true := by decide

def spectrum (z : Tree) (d : List Tree) :=
  d.map leaves = coefficients.map (value (leaves z))

theorem enough {z : Tree} {d : List Tree} (e : spectrum z d) :
    ∀ x ∈ d, 2 ≤ leaves x := by
  intro x h
  have v : leaves x ∈ d.map leaves := List.mem_map.mpr ⟨x,h,rfl⟩
  unfold spectrum at e
  rw [e] at v
  obtain ⟨c,m,g⟩ := List.mem_map.mp v
  have l := of_decide_eq_true (List.all_eq_true.mp bounds.2 c m)
  rw [← g]
  exact Nat.le_trans l (Nat.le_add_right _ _)

theorem measured (z : Tree) (l : List Tree) :
    ∃ (d r : List Tree), d.length=66 ∧ r.length=30 ∧ spectrum z d ∧
      Relay.Trace (chain (term z) l) d
        (chain (erase (env z) short.output) (r++l)) := by
  obtain ⟨w,_,_,r,e,_,_,len,n,h,_⟩ := openRule Taps.Model.okS (env z) l
  have b := reflected
  rw [e] at b
  have t : w.map affine=coefficients := Option.some.inj b
  refine ⟨w.map (erase (env z)),r,by rw [List.length_map,len]; rfl,n,?_,h⟩
  unfold spectrum
  rw [← t]
  simp only [List.map_map,Function.comp_def,evaluate]

theorem signal (z : Tree) (l : List Tree) :
    Beacon.On (chain (erase (env z) short.output) l) := by
  let v := Engine.bridge z (Taps.tail z (program []) 2)
  change Beacon.On (chain J (Beacon.flag :: Engine.t v :: l))
  exact Beacon.remain (.nil _)

#print axioms Fixed50.LastClock.evaluate
#print axioms Fixed50.LastClock.reflected
#print axioms Fixed50.LastClock.bounds
#print axioms Fixed50.LastClock.enough
#print axioms Fixed50.LastClock.measured
#print axioms Fixed50.LastClock.signal
end Fixed50.LastClock
