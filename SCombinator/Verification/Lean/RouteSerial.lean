import RouteProductive
namespace RouteSerial
open Tape ReadoutH
set_option maxHeartbeats 2400000
abbrev Bits := List Bool
variable {n : Nat}
def zero (p : Fin n) : Fin n := ⟨0,by have := p.isLt; omega⟩
def perm (p q : Fin n) : Fin n :=
  if q=p then zero p else if q=zero p then p else q
@[simp] theorem start (p : Fin n) : perm p p = zero p := by simp [perm]
@[simp] theorem exchange (p : Fin n) : perm p (zero p) = p := by
  by_cases a : zero p = p <;> simp [perm,a]
@[simp] theorem inverse (p q : Fin n) : perm p (perm p q) = q := by
  by_cases h : q=p
  · subst q; simp
  by_cases e : q=zero p
  · subst q; simp
  simp [perm,h,e]

def width (n : Nat) := (n-1).log2+1
def value : Bits → Nat
 | [] => 0
 | b::u => b.toNat + 2*value u
def digits : Nat → Nat → Bits
 | 0,_ => []
 | k+1,q => (q%2 == 1)::digits k (q/2)
@[simp] theorem lengthDigits (k q : Nat) : (digits k q).length = k := by
  induction k generalizing q <;> simp [digits, *]
theorem number (k q : Nat) (h : q < 2^k) : value (digits k q) = q := by
  induction k generalizing q with
  | zero => simp at h; simp [digits,value,h]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [digits,value,ih (q/2) (by omega)]
    rcases (show q%2=0 ∨ q%2=1 by omega) with b|b <;> rw [b] <;> simp <;> omega
def address (p q : Fin n) := digits (width n) (perm p q).val
theorem addressOK (p q : Fin n) : value (address p q) = (perm p q).val := by
  have t := Nat.lt_log2_self (n:=n-1)
  exact number _ _ (by unfold width; have := (perm p q).isLt; omega)

abbrev Entry (n : Nat) := Option (Fin n × Bool × Bool)
def encode (p : Fin n) : Entry n → Bits
 | none => [false]
 | some (q,b,d) => true::b::d::frame (address p q).reverse
def pair (M : TM n) (p i : Fin n) := [M (perm p i) false,M (perm p i) true]
def entries (M : TM n) (p : Fin n) := (List.finRange n).flatMap (pair M p)
def rom (M : TM n) (p : Fin n) := (entries M p).flatMap (encode p)
def serialize (M : TM n) (p : Fin n) (x : Bits) := frame x.reverse ++ rom M p
theorem pairCount (M : TM n) (p : Fin n) (l : List (Fin n)) :
    (l.flatMap (pair M p)).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.length_append,ih]; simp [pair,Nat.mul_succ,Nat.add_comm]
theorem select (M : TM n) (p q : Fin n) (a : Bool) :
    ∃ pre post, entries M p = pre ++ M q a :: post ∧
       pre.length = value (a :: address p q) := by
  let i := (perm p q).val
  let states := List.finRange n
  have b : i < states.length := by simp [states,i]
  have g : states = states.take i ++ perm p q :: states.drop (i+1) := by
    conv => lhs; rw [← List.take_append_drop (i+1) states,List.take_succ_eq_append_getElem b]
    simp [states,i]
  let l := (states.take i).flatMap (pair M p)
  let r := (states.drop (i+1)).flatMap (pair M p)
  have f : entries M p = l ++ [M q false,M q true] ++ r := by
    change states.flatMap (pair M p) = _
    conv => lhs; rw [g,List.flatMap_append,List.flatMap_cons]
    simp only [l,r,List.append_assoc,pair,inverse]
  have h : l.length = 2*i := by
    rw [show l = _ from rfl,pairCount,List.length_take,Nat.min_eq_left (Nat.le_of_lt b)]
  cases a with
  | false => exact ⟨l,M q true :: r,by rw [f,List.append_assoc]; rfl,by simp [value,addressOK,h,i]⟩
  | true => exact ⟨l++[M q false],r,by simp [f,List.append_assoc],by simp [value,addressOK,h,i,Nat.add_comm]⟩

def active : List (Entry n) → Nat
 | [] => 0
 | none :: xs => active xs
 | some _ :: xs => active xs+1
theorem framing (x : Bits) : (frame x).length = 2*x.length+1 := by
  induction x <;> simp [frame, *] <;> omega
theorem recordSize (p : Fin n) (s : List (Entry n)) :
    (s.flatMap (encode p)).length = s.length + (3+2*width n)*active s := by
  induction s with
  | nil => simp [active]
  | cons e s ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    cases e with
    | none => simp [encode,active]; omega
    | some e => obtain ⟨q,b,d⟩ := e; simp [encode,active,framing,address,Nat.mul_succ]; omega
theorem size (M : TM n) (p : Fin n) (x : Bits) :
    (serialize M p x).length = 2*x.length+1+2*n+(3+2*width n)*active (entries M p) := by
  rw [serialize,List.length_append,framing,List.length_reverse,rom,recordSize]
  have e : (entries M p).length = 2*n := by rw [entries,pairCount,List.length_finRange]
  rw [e]; omega

open Bare Bare.Tree BinaryCount
/-- Each constructor fixes the left child and uses the hole exactly once. -/
inductive Context
 | hole
 | right (t : Tree) (r : Context)
def fill : Context → Tree → Tree
 | .hole,r => r
 | .right t c,r => app t (fill c r)
def make : Routes60.Wd → Context
 | [] => .hole
 | a::w => .right (strip (Seal145.close (Head45.delta a))) (.right OutputGuard.T (.right S (make w)))
theorem plugOne (w : Routes60.Wd) (u : Tree) : fill (make w) u = plug w u := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [make,fill,fill,fill,ih]; rfl
def block (b : Bool) := make (RouteCount.block b)
theorem blockSize (b : Bool) (t : Tree) : SizeH.nodes (fill (block b) t) = 15168+SizeH.nodes t := by
  rw [block,plugOne,BinaryCount.size,RouteCount.slope]
def applyBits (x : Bits) (t : Tree) := x.foldr (fun b r => fill (block b) r) t
theorem compose (x y : Bits) (t : Tree) : applyBits (x++y) t = applyBits x (applyBits y t) :=
  List.foldr_append
theorem exactBlocks (w : Bits) : RouteLines.seed w = BinaryShell.seed RouteLines.ctrl
    (applyBits w (plug RouteCount.suffix (RouteCount.cap RouteLines.ctrl))) := by
  have a : ∀ t, RouteCount.chain t w = applyBits w t := by
    intro t; induction w with
    | nil => rfl
    | cons b w ih =>
      change plug (RouteCount.block b) (RouteCount.chain t w) = fill (block b) (applyBits w t)
      rw [ih,block,plugOne]
  unfold RouteLines.seed RouteCount.seed
  rw [a]
theorem exactTree (M : TM n) (p : Fin n) (x : Bits) :
    SizeH.nodes (RouteLines.seed (serialize M p x)) =
    3197733+15168*(2*x.length+1+2*n+(3+2*width n)*active (entries M p)) := by
  rw [RouteExact.route,size]
#print axioms select
#print axioms size
#print axioms blockSize
#print axioms compose
#print axioms exactBlocks
#print axioms exactTree
end RouteSerial
