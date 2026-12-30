import BinaryWriter
import BinaryShell
namespace BinaryCount
open Head45 Routes60 Indexed BinaryWriter SizeH
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
def weight : Wd → Nat
 | [] => 0
 | x::s => wt x + 6 + weight s
theorem cat (x y : Wd) : weight (x++y) = weight x + weight y := by
  induction x <;> simp [weight, *,Nat.add_assoc]

/-- At each input bit the list is fixed outside the 26 X coordinates. -/
inductive Slot | flag | other | start | away
def item (j : Stride.Digit) : Slot → Item
 | .flag => fixed 1
 | .other => update 1 true
 | .start => push false false j
 | .away => push true true j
def packet (j : Stride.Digit) (t : Slot) := row 1145 (item j t) false
def charge : Slot → Nat
 | .flag => 1644
 | .other => 1812
 | .start => 2556
 | .away => 2388
def both (b : Bool) (x : Slot) :=
  weight (packet (BinaryStack.diff true b) x) + weight (packet (BinaryStack.diff b true) x)
def fast (i : Dir) : Nat → Nat → Wd
 | 0,_ => []
 | _+1,0 => []
 | k+1,n+1 => PowerWord.digit i (fast i k (n/2)) (n%2 == 1)
theorem expansion (i : Dir) (k n : Nat) (p : n < 2^k) :
    PowerWord.mass i n = fast i k n := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simp at p; omega
    rw [this,PowerWord.mass]; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at p
    cases n with
    | zero => rw [PowerWord.mass]; rfl
    | succ n => rw [PowerWord.mass,fast,ih (n/2) (by omega)]
theorem top (i : Item) (p : i.cost ≤ 5) : row 1145 i false =
    BinaryPacket.tile (fast .B 11 (1145+i.cost+1)) [op .A (fast .A 11 1145)] i.delay i.cost 5 i.code := by
  rw [BinaryWriter.row,expansion _ 11 _ (by change _ < 2048; omega),expansion _ 11 _ (by decide)]
  rfl
theorem pushOrLow (j : Stride.Digit) (x : Slot) : (item j x).cost ≤ 5 := by
  cases x <;> decide +revert
theorem pair (b : Bool) (x : Slot) : both b x = charge x := by
  unfold both packet
  rw [top _ (pushOrLow _ _),top _ (pushOrLow _ _)]
  cases b <;> cases x <;> decide
def dummy := row 1145 (fixed 0) false
theorem fixedCost : weight dummy = 822 := by rw [dummy, top _ (by decide)]; decide
def block (j : Stride.Digit) (l : List Slot) := dummy ++ l.flatMap (packet j)
def body (b : Bool) (l : List Slot) :=
  block (BinaryStack.diff true b) l ++ block (BinaryStack.diff b true) l
def mass : List Slot → Nat
 | [] => 0
 | x::s => charge x + mass s
theorem total (b : Bool) (l : List Slot) :
   weight (body b l) = 1644 + mass l := by
  simp only [body,block,cat,fixedCost]
  induction l with
  | nil => rfl
  | cons x s ih =>
    rw [List.flatMap_cons,List.flatMap_cons,cat,cat,mass]
    have := pair b x
    unfold both at this
    omega
open Bare Bare.Tree
def place (x : Term) (r : Tree) :=
  app (strip (Seal145.close (Head45.delta x))) (app OutputGuard.T (app S r))
def plug (w : Wd) (r : Tree) := w.foldr place r
theorem size (w : Wd) (r : Tree) : nodes (plug w r) = 2*weight w + nodes r := by
  induction w with
  | nil => simp [weight,plug]
  | cons a w ih =>
    have := SizeH.total (Head45.delta a)
    change nodes (place a (plug w r)) = _
    simp only [place,nodes,OutputGuard.T,weight,ih] at *
    simp only [Head45.delta,wt] at this ⊢
    omega
def input (l : List Slot) (r : Tree) (w : List Bool) :=
  w.foldr (fun b t => plug (body b l) t) r
theorem affine (l : List Slot) (r : Tree) (w : List Bool) :
    nodes (input l r w) = nodes r + (2*(1644+mass l))*w.length := by
  induction w with
  | nil => simp [input]
  | cons b w ih =>
    change nodes (plug (body b l) (input l r w)) = _
    rw [size,total,ih,List.length_cons,Nat.mul_succ]; omega

/-- Only the measured static census and the two constant sizes are parameters. -/
theorem binary (p r : Tree) (l : List Slot) (w : List Bool)
    (control : nodes p = 112128795) (base : nodes r = 113090219)
    (census : mass l = 96*1644 + 68*1812 + 2556 + 25*2388) :
    nodes (BinaryShell.seed p (input l r w)) = 225219041+689880*w.length := by
  simp only [BinaryShell.seed,BinaryShell.program,BinaryShell.top,BinaryShell.A,
    BinaryShell.data,OutputGuard.F,OutputGuard.T,nodes,control,affine,base,census]
  omega
#print axioms pair
#print axioms size
#print axioms binary
end BinaryCount
