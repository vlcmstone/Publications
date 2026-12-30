import RelaySegment

namespace Relay.Digits
open Bare Bare.Tree Input Packets
open Blocks (Version digit)
open Machine (Eval)
open Segment (Seg via)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {w r : List Tree} {n i j k : Nat}

def Fold (r : List Tree) (i : Nat) :=
  ∀ (l : List Tree) {bit out}, Eval A l (a i) bit out → Eval G l r bit out
def Jump (r : List Tree) (n i : Nat) :=
  ∀ (l : List Tree) {bit out}, Eval A l (a i) bit out →
    Eval A (b n ++ G::l) r bit out
def Skip (w : List Tree) (n : Nat) := Seg A (b n) w A [] []
def Block (w : List Tree) (n i j : Nat) :=
  Skip w n ∧ ∃ rem, Seg G [] w G rem [] ∧ Seg A rem (a i) A [] (a j)

theorem zero (f : Fold w i) : Jump w 0 i := by
  intro l bit out g
  exact .left (f l g)
theorem jump (h : Skip w k) (f : Jump r n i) : Jump (w++r) (k+n) i := by
  intro l bit out g
  rw [b,List.replicate_add,List.append_assoc]
  exact h (b n ++ G::l) r (f l g)
theorem past (h : Skip w k) (f : Fold r i) : Jump (w++r) k i :=
  jump h (zero f)
theorem pay (h : Block w n i j) (f : Fold r i) : Fold (w++r) j := by
  obtain ⟨_,rem,c,p⟩ := h
  intro l bit out g
  have j' : Eval A l (a j ++ []) bit out := by rw [List.append_nil]; exact g
  have y : Eval A (rem++l) (a i ++ []) bit out := p l [] j'
  rw [List.append_nil] at y
  exact c l r (f (rem++l) y)
theorem skipBoth (u : Skip w n) (v : Skip r i) : Skip (w++r) (n+i) := by
  intro l t bit out g
  change Eval A (b (n+i) ++ l) ((w++r)++t) bit out
  rw [b,List.replicate_add,List.append_assoc,List.append_assoc]
  exact u (b i ++ l) (r++t) (v l t g)

def left : Version → Bool → List Tree
  | .relay, false => tile 1 1 2
  | .relay, true => tile 1 0 2
  | .balanced, false => [op B [op B [B],G,A]] ++ a 3
  | .balanced, true => [op A [op B [G,B]]] ++ a 4
def right : Version → Bool → List Tree
  | .relay, false => tile 2 1 3
  | .relay, true => tile 2 2 3
  | .balanced, false => [op A [op A [op B [B]],G,A]] ++ a 5
  | .balanced, true => [op A [op B [op B [B]],G,op A [A]]] ++ a 4
def stock (bit : Bool) := bif bit then 2 else 1
theorem split (v : Version) (x : Bool) :
    digit v x = left v x ++ right v x := by
  cases v <;> cases x <;> rfl

theorem lowFirst : Block (tile 1 1 2) 2 1 1 :=
  ⟨via 33 (by constructor <;> rfl'),[B,op A [A]],via 52 (by constructor <;> rfl'),via 5 (by constructor <;> rfl')⟩
theorem highFirst : Block (tile 1 0 2) 2 2 1 :=
  ⟨via 24 (by constructor <;> rfl'),[B,A],via 37 (by constructor <;> rfl'),via 3 (by constructor <;> rfl')⟩
theorem lowNext : Block (tile 2 1 3) 3 1 1 :=
  ⟨via 39 (by constructor <;> rfl'),[B,op A [A]],via 60 (by constructor <;> rfl'),via 5 (by constructor <;> rfl')⟩
theorem highNext : Block (tile 2 2 3) 3 1 2 :=
  ⟨via 48 (by constructor <;> rfl'),[B,op A [A,A]],via 75 (by constructor <;> rfl'),via 7 (by constructor <;> rfl')⟩
theorem fstBlock (v : Version) (x : Bool) : Block (left v x) 2 (stock x) 1 := by
  cases v <;> cases x
  · exact lowFirst
  · exact highFirst
  · exact ⟨via 23 (by constructor <;> rfl'),[A],via 37 (by constructor <;> rfl'),via 1 (by constructor <;> rfl')⟩
  · exact ⟨via 26 (by constructor <;> rfl'),[B],via 42 (by constructor <;> rfl'),via 2 (by constructor <;> rfl')⟩
theorem sndBlock (v : Version) (x : Bool) : Block (right v x) 3 1 (stock x) := by
  cases v <;> cases x
  · exact lowNext
  · exact highNext
  · exact ⟨via 38 (by constructor <;> rfl'),[A],via 63 (by constructor <;> rfl'),via 1 (by constructor <;> rfl')⟩
  · exact ⟨via 46 (by constructor <;> rfl'),[op A [A]],via 77 (by constructor <;> rfl'),via 3 (by constructor <;> rfl')⟩

theorem skipDigit (v : Version) (x : Bool) : Skip (digit v x) 5 := by
  rw [split]
  exact skipBoth (fstBlock v x).1 (sndBlock v x).1
theorem insert (v : Version) (x : Bool) (f : Fold r 1) :
    Fold (digit v x ++ r) 1 ∧ Jump (digit v x ++ r) 2 (stock x) ∧
    Jump (digit v x ++ r) 5 1 := by
  refine ⟨?_,?_,past (skipDigit v x) f⟩
  · rw [split,List.append_assoc]
    exact pay (fstBlock v x) (pay (sndBlock v x) f)
  · rw [split,List.append_assoc]
    exact past (fstBlock v x).1 (pay (sndBlock v x) f)

theorem digits (v : Version) (l : List Bool) (f : Fold r 1) :
    Fold (l.flatMap (digit v) ++ r) 1 := by
  induction l with
  | nil => exact f
  | cons x l ih =>
    rw [List.flatMap_cons,List.append_assoc]
    exact (insert v x ih).1
theorem offset (v : Version) (l : List Bool) :
    Skip (l.flatMap (digit v)) (5*l.length) := by
  induction l with
  | nil => intro l r b o h; exact h
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact skipBoth (skipDigit v x) ih

#print axioms Relay.Digits.pay
#print axioms Relay.Digits.split
#print axioms Relay.Digits.fstBlock
#print axioms Relay.Digits.sndBlock
#print axioms Relay.Digits.insert
#print axioms Relay.Digits.digits
#print axioms Relay.Digits.offset
end Relay.Digits
