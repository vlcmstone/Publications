import F50Bank

namespace Fixed50.Physical
open Bare Bare.Tree Relay Input
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def height : Tree → Nat
  | S => 0
  | app f x => max (height f) (height x) + 1

theorem cells (l : List Tree) (r : Tree) :
    height (load l r) = max (height (load l S)) (height r + 3*l.length) := by
  induction l with
  | nil => change height r = max 0 (height r + 3*0); omega
  | cons h t ih =>
    change height (cell h (load t r)) = max (height (cell h (load t S))) _
    simp only [cell,height,OutputGuard.T,List.length_cons,ih]
    omega

theorem frame (y : Tree) (l : List Tree) (x : Tree) :
    height (app y (BinaryShell.data (load l x))) =
      max (height (app y (BinaryShell.data (load l S)))) (height x + 3*l.length+2) := by
  have b := cells l x
  simp only [BinaryShell.data,height,OutputGuard.T,b]
  omega

theorem outside (x : Tree) :
    height (outer x) = max (height (outer S)) (height x + 3*front.length+2) :=
  frame (app (app S (BinaryShell.program controller)) (Boot.marker 0)) front x

theorem letter (u : Bool) (x : Tree) :
    height (bit u x) = max (height (bit u S)) (height x + 30) := by
  have e : (Blocks.digit .balanced u).length = 10 := Blocks.width .balanced u
  unfold bit
  rw [cells _ x,e]

theorem sides (u : Bool) : height (bit u S) ≤ 75 := by
  cases u <;> decide

theorem depth (w : Word) (x : Tree) (d : 75 ≤ height x) :
    height (w.foldr bit x) = height x + 30*w.length := by
  induction w with
  | nil => simp
  | cons u t ih =>
    rw [List.foldr_cons,letter,ih,List.length_cons]
    have h := sides u
    omega

theorem affine (w : Word) (s : SizeH.nodes (seed []) = 1315029)
    (b : height Z = 3250) (h : height (outer S) = 3191) (l : front.length = 355) :
    SizeH.nodes (seed w) = 1315029 + 648*w.length ∧ height (seed w) = 4317 + 30*w.length := by
  constructor
  · rw [size,s]
  · have low : 75 ≤ height Z := le_trans (show 75 ≤ 3250 by decide) b.ge
    rw [fold,outside,depth _ _ low,h,b,l]
    omega

#print axioms Fixed50.Physical.cells
#print axioms Fixed50.Physical.frame
#print axioms Fixed50.Physical.outside
#print axioms Fixed50.Physical.letter
#print axioms Fixed50.Physical.sides
#print axioms Fixed50.Physical.depth
#print axioms Fixed50.Physical.affine
end Fixed50.Physical
