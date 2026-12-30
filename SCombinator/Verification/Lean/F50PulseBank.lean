import F50LiteralMask
import RelayEnvelope

/- The list counts alternatives of open substitutions, including
   repetitions. Repetition never changes membership in this bank. -/
namespace Fixed50.PulseBank
open Relay.Language (Arc offers count cues)
open Relay.Envelope (choices)
open Fixed50.LiteralMask (tokens fold Sub starts first fromOr squeeze monotone stem)
set_option maxHeartbeats 4200000
set_option maxRecDepth 12288

def size (f : Nat → List Arc) : Nat := ((List.range 11).map (fun s => (f s).length)).sum
theorem alternatives : size offers=317 ∧ size choices=321 ∧
    size (fun s => (choices s).eraseDups)=271 := by
  refine ⟨?_,?_,?_⟩ <;> rfl'

/- An untrusted suggestion for upper sets. Expand position 2n−1 or 2n
   into a stem and include every suffix of that stem. None of the
   arguments below assumes these numbers describe states of Reader106. -/
def suggestion : Nat → Nat
  | 0 => 1
  | 1 => 6
  | 2 => 100862
  | 3 => 81654
  | 4 => 144358
  | 5 => 480
  | 6 => 34798
  | 7 => 2558
  | 8 => 6240
  | 9 => 3080190
  | 10 => 126
  | _ => 0
def includeAt (p : Bool) (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 =>
      includeAt p x n |||
        (if x.testBit (2*n+1) then fold p 1 (stem true (n+1)) else 0) |||
        (if x.testBit (2*n+2) then fold p 1 (stem false (n+1)) else 0)

def cap (p : Bool) (s : Nat) := includeAt p (suggestion s) 11
def Fits (p : Bool) (s m : Nat) := m.testBit 0=true ∧ Sub m (cap p s)

theorem initial (p : Bool) : Fits p 0 1 := by
  refine ⟨Nat.testBit_one_zero,first ?_⟩
  cases p <;> decide

def marks (h : Nat) : Nat → List Bool → List Nat
  | _, [] => []
  | i, _::w => (if i=16 then h else 0) :: marks h (i+1) w

def merge (a b : List Nat) := List.zipWith (fun i j => max i j) a b
def output (x y : Nat) (w : List Bool) := merge (tokens true x w) (tokens false y w)

def cover (p : Bool) (s : Nat) (a : Arc) : Bool :=
  let w := a.2.2
  let m := cap p s
  let n := cap p a.1
  decide ((fold p m w ||| n) = n ∧ tokens p 1 w = tokens p m w)

def audit (s : Nat) (a : Arc) : Bool :=
  let h := a.2.1
  let w := a.2.2
  decide (a.1<11 ∧ (h=0 ∨ (h=2 ∧ w.length=66) ∨ (h=3 ∧ w.length=70)) ∧
    output 1 1 w = marks h 0 w ∧ cover true s a=true ∧ cover false s a=true)

def batch (s : Nat) := (choices s).all (audit s)
theorem check0 : batch 0=true := by rfl'
theorem check1 : batch 1=true := by rfl'
theorem check2 : batch 2=true := by rfl'
theorem check3 : batch 3=true := by rfl'
theorem check4 : batch 4=true := by rfl'
theorem check5 : batch 5=true := by rfl'
theorem check6 : batch 6=true := by rfl'
theorem check7 : batch 7=true := by rfl'
theorem check8 : batch 8=true := by rfl'
theorem check9 : batch 9=true := by rfl'
theorem check10 : batch 10=true := by rfl'

theorem bank : (List.range 11).all batch=true := by
  have e : List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] := by decide
  simp only [e,List.all_cons,List.all_nil,check0,check1,check2,check3,check4,
    check5,check6,check7,check8,check9,check10,Bool.true_and]

variable {p : Bool} {s m x y : Nat} {a : Arc}
theorem advance (e : cover p s a=true) (f : Fits p s m) :
    Fits p a.1 (fold p m a.2.2) ∧ tokens p m a.2.2=tokens p 1 a.2.2 := by
  unfold cover at e
  dsimp only at e
  obtain ⟨g,b⟩ := of_decide_eq_true e
  have z := fromOr g
  have l := monotone f.2 p a.2.2
  exact ⟨⟨starts f.1 _ _,fun i h => z i (l i h)⟩,
    (squeeze (first f.1) f.2 _ _ b).trans b.symm⟩

theorem step (h : s<11) (e : a ∈ choices s) (f : Fits true s x) (g : Fits false s y) :
    a.1<11 ∧
    (a.2.1=0 ∨ (a.2.1=2 ∧ a.2.2.length=66) ∨ (a.2.1=3 ∧ a.2.2.length=70)) ∧
    output x y a.2.2 = marks a.2.1 0 a.2.2 ∧
    Fits true a.1 (fold true x a.2.2) ∧ Fits false a.1 (fold false y a.2.2) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp bank s (List.mem_range.mpr h)) a e
  unfold audit at ok
  dsimp only at ok
  obtain ⟨t,r,w,l,d⟩ := of_decide_eq_true ok
  obtain ⟨fx,px⟩ := advance l f
  obtain ⟨fy,py⟩ := advance d g
  refine ⟨t,r,?_,fx,fy⟩
  unfold output at w ⊢
  rw [px,py,w]

theorem length (p : Bool) (w : List Bool) (m : Nat) :
    (tokens p m w).length=w.length := by
  induction w generalizing m with
  | nil => rfl
  | cons b w ih => simp only [LiteralMask.tokens,List.length_cons,ih]

theorem splitOutput (x y : Nat) (v w : List Bool) :
    output x y (v++w) =
      output x y v ++ output (fold true x v) (fold false y v) w := by
  unfold output merge
  rw [LiteralMask.splice,LiteralMask.splice,List.zipWith_append ((length true v x).trans
    (length false v y).symm)]

#print axioms Fixed50.PulseBank.alternatives
#print axioms Fixed50.PulseBank.initial
#print axioms Fixed50.PulseBank.check0
#print axioms Fixed50.PulseBank.check1
#print axioms Fixed50.PulseBank.check2
#print axioms Fixed50.PulseBank.check3
#print axioms Fixed50.PulseBank.check4
#print axioms Fixed50.PulseBank.check5
#print axioms Fixed50.PulseBank.check6
#print axioms Fixed50.PulseBank.check7
#print axioms Fixed50.PulseBank.check8
#print axioms Fixed50.PulseBank.check9
#print axioms Fixed50.PulseBank.check10
#print axioms Fixed50.PulseBank.bank
#print axioms Fixed50.PulseBank.advance
#print axioms Fixed50.PulseBank.step
#print axioms Fixed50.PulseBank.length
#print axioms Fixed50.PulseBank.splitOutput
end Fixed50.PulseBank
