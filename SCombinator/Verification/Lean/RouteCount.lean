import BinaryCount
import RouteParts
namespace RouteCount
open Bare Bare.Tree OutputGuard SizeH BinaryCount
open Routes60 Dir Indexed BinaryPacket
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

abbrev Digits := List Stride.Digit
def bit : Bool → Digits | false => [1,0,2] | true => [0,1,2]
def slot (h r k : Nat) (ds : Digits) :=
  let n := 1+3*ds.length
  tile (fast B 8 (h+n+1)) [op A (fast A 8 h)] (r-1) n k (op A (RouteParts.emission ds))
theorem actual (h r k : Nat) (ds : Digits) (p : h+(1+3*ds.length)+1 < 256) :
    slot h r k ds =
    tile (PowerWord.mass B (h+(1+3*ds.length)+1)) [op A (PowerWord.mass A h)]
      (r-1) (1+3*ds.length) k (op A (RouteParts.emission ds)) := by
  rw [expansion _ 8 _ (by change _ < 256; omega),expansion _ 8 _ (by change _ < 256; omega)]
  rfl
def gap (n : Nat) := [op A (fast A 8 (n-1))]
def front := gap 3 ++ slot 149 4 2 [] ++ slot 212 1 2 [] ++ gap 144
def lane (ds : Digits) := slot 229 1 10 ds
def bank (ds : Digits) := (List.replicate 6 (lane ds)).flatten
def block (b : Bool) := front ++ lane (bit b) ++ bank []
def bottom := front ++ bank [1,1] ++ lane []
def ending := gap 153 ++ [77,66,55,44,33,22,12].flatMap (fun n => slot n 1 10 []) ++ Indexed.os 3
def suffix := bottom ++ ending
theorem slope (b : Bool) : weight (block b) = 7584 := by cases b <;> decide
theorem intercept : weight suffix = 15612 := by decide
def ds := app S (app (app S (app S T)) S)
def cap (p : Tree) := app ds (app S (app (app S (app T p)) ds))
def chain (r : Tree) (w : List Bool) := w.foldr (fun b t => plug (block b) t) r
def seed (p : Tree) (w : List Bool) :=
  BinaryShell.seed p (chain (plug suffix (cap p)) w)
theorem linear (r : Tree) (w : List Bool) :
    nodes (chain r w) = nodes r + 15168*w.length := by
  induction w with
  | nil => simp [chain]
  | cons b w ih =>
    change nodes (plug (block b) (chain r w)) = _
    rw [size,slope,ih,List.length_cons,Nat.mul_succ]; omega
theorem general (p : Tree) (w : List Bool) :
    nodes (seed p w) = 2*nodes p + 31283 + 15168*w.length := by
  simp only [seed,BinaryShell.seed,BinaryShell.program,BinaryShell.top,BinaryShell.A,
     BinaryShell.data,OutputGuard.F,nodes,linear,size,intercept,cap,ds,T]
  omega
theorem exactSize (p : Tree) (w : List Bool) (ctrl : nodes p = 1583225) :
    nodes (seed p w) = 3197733 + 15168*w.length := by rw [general,ctrl]
#print axioms actual
#print axioms slope
#print axioms intercept
#print axioms general
#print axioms exactSize
end RouteCount
