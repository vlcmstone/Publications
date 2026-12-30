import RelayQuestionCube
import RelayShapeCode

/- The direct observation is synthesized before any attempted promotion.
   The parameter A may be any proposed vector for each child. -/
namespace Relay.DirectRead
open Bare Bare.Tree
open LeftmostH (ar)
open Look (scan arms)
open ShapeCode (clip)
open Question (DFA Cube code signal)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {n m : Nat} {Q : DFA n m} {x y : Tree} {d : Nat}

structure Base (n m : Nat) where
  tag : Tree
  arity : Nat
  on : Bool
  word : List Nat
  cut : Bool
  openPair : Option (Cube n m)
  children : Cube n m

def kids (Q : DFA n m) (A : Tree → Cube n m) : Tree → Cube n m
 | S => Question.nothing n m
 | app a b => Question.pair Q (A a) (A b)

def atCut (Q : DFA n m) (A : Tree → Cube n m) (t : Option Tree) : Option (Cube n m) :=
  (arms t).map fun (a,b) => Question.pair Q (A a) (A b)

def base (Q : DFA n m) (A : Tree → Cube n m) (x : Tree) : Base n m :=
  ⟨clip ShapeCode.limit x,min 4 (ar x),signal x,code n x,(scan x).2.isSome,atCut Q A (scan x).2,kids Q A x⟩

def join (Q : DFA n m) (l r : Base n m) (a b : Cube n m) : Base n m :=
  let e := Markers.note r.tag
  let fires := decide (e=some 8)
  ⟨ShapeCode.join l.tag r.tag,min 4 (l.arity+1),
   l.on || (decide (2≤l.arity) && decide (r.tag=Beacon.flag)),
   if fires then [] else (e.toList++l.word).take (Trailer.width n+3),
   fires || l.cut,
   if fires then (if 4≤l.arity then some l.children else none) else l.openPair,
   Question.pair Q a b⟩

def leaf (n m : Nat) : Base n m := ⟨S,0,false,[],false,none,Question.nothing n m⟩

theorem leafOK (Q : DFA n m) (A : Tree → Cube n m) :
    leaf n m=base Q A S := by
  have h : clip ShapeCode.limit S=S := by cases ShapeCode.limit <;> rfl
  simp only [base,h,leaf];rfl

theorem columnSize (t : Tree) : (args t []).length = ar t := by
  have h := LeftmostH.width S (args t [])
  rw [show Contract.chain S (args t []) = t from Contract.build t [],ar,Nat.zero_add] at h
  exact h.symm

theorem extra (t : List Tree) (x : Tree) :
    Beacon.flag ∈ (t++[x]).drop 2 ↔ Beacon.flag ∈ t.drop 2 ∨ 2≤t.length ∧ x=Beacon.flag := by
  cases t with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons => simp [eq_comm]

theorem onJoin (x y : Tree) :
    (signal x || (decide (2≤min 4 (ar x)) && decide (clip ShapeCode.limit y=Beacon.flag))) =
      signal (app x y) := by
  have g : args (app x y) []=args x [] ++ [y] := BinaryShell.argCat x [] [y]
  apply Bool.eq_iff_iff.mpr
  simp only [signal,g,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    ShapeCode.sameFlag,extra,columnSize]
  have h : 2≤min 4 (ar x) ↔ 2≤ar x := by omega
  rw [h]

theorem armJoin (Q : DFA n m) (A : Tree → Cube n m) (x : Tree) :
    (if 4≤min 4 (ar x) then some (kids Q A x) else none) = atCut Q A (some x) := by
  cases x with
  | S => rfl
  | app a b =>
    have h : 4≤min 4 (ar (app a b)) ↔ 3≤ar a := by rw [ar];omega
    simp only [h,atCut,arms,kids]
    split <;> rfl

theorem joinOK (Q : DFA n m) (A : Tree → Cube n m) (x y : Tree) :
    join Q (base Q A x) (base Q A y) (A x) (A y)=base Q A (app x y) := by
  have len : min 4 (min 4 (ar x)+1)=min 4 (ar x+1) := by omega
  simp only [join,base,ShapeCode.sameLetter,ShapeCode.pair,ar,len,Question.code,scan]
  have o := onJoin x y
  have v := armJoin Q A x
  simp at o v
  cases h : Markers.note y with
  | none => simp [kids];exact o
  | some i =>
    by_cases k : i=8
    · subst i
      simp [show kids Q A (app x y) = Question.pair Q (A x) (A y) from rfl]
      exact ⟨o,v⟩
    · simp [k,kids]
      refine ⟨o,?_⟩
      rw [List.take_take,Nat.min_eq_left (by omega)]

#print axioms Relay.DirectRead.leafOK
#print axioms Relay.DirectRead.onJoin
#print axioms Relay.DirectRead.armJoin
#print axioms Relay.DirectRead.joinOK
end Relay.DirectRead
