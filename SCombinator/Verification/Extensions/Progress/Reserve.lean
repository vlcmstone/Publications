import Rounds
namespace Reserve
open Robust Robust.Tree Activation
local infixl:65 " ⬝ₛ " => Tree.ap
def install (q : Tree) : List Tree → Tree
 | [] => q
 | b::bs => O (O (install q bs)) ⬝ₛ b
def rows (flag j : Tree) : List (Tree × Tree) → Tree
 | [] => j ⬝ₛ flag
 | (q,w)::rs => install q [s,save (rows flag j rs),T,s,w]
def cap (d p : Tree) := d ⬝ₛ O (O (t p) ⬝ₛ d)
def fill (b : Tree) : List Tree → Tree
 | [] => b
 | h::hs => O (O (O h)) ⬝ₛ t (O (fill b hs))
def payload (d flag j : Tree) (r : List (Tree × Tree)) (cs : List Tree) :=
  t (fill (cap d (rows flag j r)) cs)
def strip : Nat → Tree → Option Tree
 | 0, u => some u
 | n+1, ap _ (ap _ (ap s u)) => strip n u
 | _,_ => none
theorem recover (b : Tree) (cs : List Tree) :
    strip cs.length (fill b cs) = some b := by
  induction cs with
  | nil => rfl
  | cons h hs ih => exact ih
variable {j k : Tree}
theorem program (e : Step j k) (flag) (rs) :
    Step (rows flag j rs) (rows flag k rs) := by
  induction rs with
  | nil => exact .l _ e
  | cons a rs ih =>
    cases a
    exact .l _ (.r _ (.r _ (.r _ (.r _ (.r _ (.r _ (.l _ (.r _ (.r _ ih)))))))))
theorem cells (e : Step j k) (cs) : Step (fill j cs) (fill k cs) := by
  induction cs with
  | nil => exact e
  | cons _ _ ih => exact .r _ (.r _ (.r _ ih))
theorem dataStep (e : Step j k) (d flag r cs) :
    Step (payload d flag j r cs) (payload d flag k r cs) :=
  .r _ (cells (.r _ (.r _ (.l _ (.r _ (.r _ (program e flag r)))))) cs)
theorem before (e : Step j k) (f m d flag r cs) :
    Step (s ⬝ₛ f ⬝ₛ m ⬝ₛ payload d flag j r cs)
         (s ⬝ₛ f ⬝ₛ m ⬝ₛ payload d flag k r cs) :=
  .r _ (dataStep e d flag r cs)
theorem after (e : Step j k) (a m d flag r cs) :
    Step (a ⬝ₛ (m ⬝ₛ payload d flag j r cs))
         (a ⬝ₛ (m ⬝ₛ payload d flag k r cs)) :=
  .r _ (.r _ (dataStep e d flag r cs))
#print axioms recover
#print axioms program
#print axioms before
#print axioms after
end Reserve
