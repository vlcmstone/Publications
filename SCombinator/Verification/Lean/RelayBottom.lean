import RelayDigits

namespace Relay.Bottom
open Bare Bare.Tree Input Packets Digits
open Blocks (Version digit)
open Compile (romEnd internal)
open Machine (Eval)
open Segment (via)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {r : List Tree} {i j : Nat}

def Empty (ordinary : Bool) (w : List Tree) :=
  Fold w 1 ∧ Jump w 2 (bif ordinary then 1 else 2) ∧ Jump w 5 2
theorem terminal : Fold [A] 1 := by
  intro l b o g
  exact .peek g
theorem midOrd : Block (tile 2 0 3) 3 2 1 :=
  ⟨via 30 (by constructor <;> rfl'),[B,A],via 45 (by constructor <;> rfl'),via 3 (by constructor <;> rfl')⟩
theorem midInt : Block (tile 2 1 3) 3 2 2 :=
  ⟨lowNext.1,[B,op A [A]],via 60 (by constructor <;> rfl'),via 5 (by constructor <;> rfl')⟩

/-- The extra spare is traversed on entry by G. Skipping the literal
    packet consumes only three units. The spare stays a separate address. -/
theorem deep : Block (tile 3 2 3 ++ [A]) 4 1 2 :=
  ⟨via 54 (by constructor <;> rfl'),[B,op A [A,A]],via 83 (by constructor <;> rfl'),via 7 (by constructor <;> rfl')⟩
theorem spare : Skip [A] 1 := via 2 (by constructor <;> rfl')
theorem finalSkip : Skip (tile 3 2 3) 3 := via 52 (by constructor <;> rfl')
theorem ordinary (h : Fold r 2) :
    Empty true (tile 1 1 2 ++ (tile 2 0 3 ++ r)) := by
  have k := pay midOrd h
  exact ⟨pay lowFirst k,past lowFirst.1 k,jump lowFirst.1 (past midOrd.1 h)⟩
theorem inside (h : Fold r 2) :
    Empty false (tile 1 0 2 ++ (tile 2 1 3 ++ r)) := by
  have k := pay midInt h
  exact ⟨pay highFirst k,past highFirst.1 k,jump highFirst.1 (past midInt.1 h)⟩
theorem endTape : Empty true Compile.rear := by
  simpa only [Compile.rear,romEnd,List.append_assoc] using ordinary (pay highNext terminal)
theorem endRom (h : Fold r 1) : Empty true (romEnd 1 ++ [A] ++ r) := by
  simpa only [romEnd,List.append_assoc] using ordinary (pay deep h)
theorem endInternal (h : Fold r 1) : Empty false (internal ++ [A] ++ r) := by
  simpa only [internal,List.append_assoc] using inside (pay deep h)

def Look (w : List Tree) (n : Nat) (bit : Bool) :=
  Eval A (b n ++ [G,B,B]) w bit []
theorem one (h : Jump r i 1) : Look r i true :=
  h [B,B] (.left (.right (.left .hit)))
theorem two (h : Jump r i 2) : Look r i false :=
  h [B,B] (.left (.right (.left (.right (.miss [])))))
theorem test (v : Version) (w : List Bool) (f : Empty (Rows.emptyLow j) r) (rank : Nat) :
    Look (w.flatMap (digit v) ++ r) (rankOffset rank) (Rows.test j w rank) := by
  match rank with
  | 0 => exact one (zero (digits v w f.1))
  | 1 =>
    cases w with
    | nil =>
      have g := f.2.1
      change Look r 2 (Rows.emptyLow j)
      cases e : Rows.emptyLow j <;> rw [e] at g
      · exact two g
      · exact one g
    | cons x w =>
      rw [List.flatMap_cons,List.append_assoc]
      have g := (insert v x (digits v w f.1)).2.1
      cases x
      · exact one g
      · exact two g
  | k+2 =>
    cases w with
    | nil => exact two f.2.2
    | cons x w =>
      rw [List.flatMap_cons,List.append_assoc]
      exact one (insert v x (digits v w f.1)).2.2

def tape (v : Version) (w : List Bool) := w.flatMap (digit v) ++ Compile.rear
def programTail (v : Version) (w : List Bool) := romEnd 1 ++ [A] ++ tape v w
def image (v : Version) (r w : List Bool) := r.flatMap (digit v) ++ programTail v w
def shared (v : Version) (r w : List Bool) := internal ++ [A] ++ image v r w
theorem initial (v : Version) (r w : List Bool) :
    Empty true Compile.rear ∧ Empty true (programTail v w) ∧ Empty false (shared v r w) := by
  have d := endRom (digits v w endTape.1)
  exact ⟨endTape,d,endInternal (digits v r d.1)⟩
theorem shape (v : Version) (r w : List Bool) :
    Compile.data v r w = Packets.initial v r.length ++ [A] ++ shared v r w := by
  simp only [Compile.data,Compile.front,shared,image,programTail,tape,List.append_assoc]
theorem skipInternal : Skip ([A] ++ internal) 9 :=
  skipBoth spare (skipBoth (skipBoth highFirst.1 midInt.1) finalSkip)
theorem skipRom : Skip (romEnd 1) 8 := skipBoth (skipBoth lowFirst.1 midOrd.1) finalSkip
theorem skipToTape (v : Version) (r : List Bool) :
    Skip ([A] ++ internal ++ [A] ++ r.flatMap (digit v) ++ romEnd 1) (18+5*r.length) := by
  rw [show 18+5*r.length = 9+1+5*r.length+8 by omega]
  exact skipBoth (skipBoth (skipBoth skipInternal spare) (offset v r)) skipRom

#print axioms Relay.Bottom.deep
#print axioms Relay.Bottom.endTape
#print axioms Relay.Bottom.endRom
#print axioms Relay.Bottom.endInternal
#print axioms Relay.Bottom.test
#print axioms Relay.Bottom.initial
#print axioms Relay.Bottom.shape
#print axioms Relay.Bottom.skipInternal
#print axioms Relay.Bottom.skipToTape
end Relay.Bottom
