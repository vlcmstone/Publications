import RelayQuestionCube

/- Evaluate all finite addresses with one Boolean vector at each
   materialized pair. The whole tape is absent from the vector. -/
namespace Relay.Question
open Bare Bare.Tree
open Search (Bits)
open Look (Label scan arms spot terminal decode)
open Radius (inspect reader)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat} {p q z : Fin n} {d : Fin m} {c : Tape.Cfg n}
  {a b x y : Tree} {s : Bits} {ids : List Nat} {w i : Bool}

open Early (Patch Kept)
open Growth (leaves)
open Radius (Region Offspring)
open Blocks (Version)
variable {v : Version} {M : ROM.Machine n} {u w₀ : Bits} {Q : DFA n m} {k : Nat}

def table (Q : DFA n m) : Nat → Tree → Cube n m
 | 0,_ => nothing n m
 | k+1,x =>
   match arms (scan (inspect x)).2 with
   | none => nothing n m
   | some (a,b) => pair Q (compiled Q (inspect a) (table Q k a)) (compiled Q (inspect b) (table Q k b))

theorem tableOK (law : Service.Laws v) (q : Patch x y) (d : Region (Offspring v p M u) x)
    (keep : Kept v x) (len : leaves x<k) : kids Q (inspect x) (table Q k x) := by
  induction q generalizing k with
  | @still x y f e =>
    cases k with
    | zero => contradiction
    | succ k =>
      have h : arms (scan (inspect x)).2=none := by
        rw [Radius.stay f e]
        exact Early.idle f e
      rw [table,h]
      exact blank h
  | @split x y a b d' t r g f j h k' left right =>
    cases k with
    | zero => contradiction
    | succ k =>
      have t' : arms (scan (inspect x)).2=some (a,b) := by rw [Radius.reveal d g f j,j.read]
      obtain ⟨i,z⟩ := d.branches _ f.path _ _ j.read
      obtain ⟨f₁,f₂⟩ := j.inside (keep.down f.path)
      obtain ⟨e₁,e₂⟩ := f.shrink keep j.read
      rw [table,t']
      exact join t' (combine (left (k:=k) (i.region law) f₁ (by omega)))
        (combine (right (k:=k) (z.region law) f₂ (by omega)))

def decideAt (Q : DFA n m) (p : Fin n) (x : Tree) :=
  root Q p (table Q (leaves x+1) x)

theorem decideOK (law : Service.Laws v)
    (h : Free.Path (Compile.machine v (Cycle.image p M u) w₀) x) :
    decideAt Q p x=true ↔ found Q Q.start
      (fun s => reader p s (Contract.input p w₀) (inspect x)) := by
  have keep : Kept v x := ⟨Markers.Guard.physical v _ _ h,
    Birth.map (Origin.physical v _ _ h) (fun _ _ _ => trivial)⟩
  obtain ⟨_,f,_⟩ := Early.original law p M u w₀ h
  exact rootRead (tableOK law f ((Radius.root law p M u w₀).down h) keep (Nat.lt_succ_self _)) rfl

#print axioms Relay.Question.tableOK
#print axioms Relay.Question.decideOK
end Relay.Question
