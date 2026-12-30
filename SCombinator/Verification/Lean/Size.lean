import Loader
namespace SizeH
open Stride Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove
set_option maxHeartbeats 1500000
def nodes : Bare.Tree → Nat
 | .S => 1
 | .app a b => nodes a + nodes b + 1
def wt : Term → Nat
 | S => 1
 | atom _ => 4
 | ap a b => wt a + wt b
def cost : Wd → Nat
 | [] => 0
 | x::xs => wt x + 12 + cost xs
theorem total (t : Term) : nodes (Bare.strip (Seal145.close t)) + 1 = 2*wt t := by
 induction t with
 | S | atom => rfl
 | ap a b i j => rw [Seal145.close,Bare.strip,nodes,wt]; omega
@[simp] theorem cat (a b : Wd) : cost (a++b) = cost a + cost b := by
 induction a <;> simp [cost, *,Nat.add_assoc]
theorem one (x k : Term) : wt (install k (row x)) = wt k + wt x + 12 := by
 simp [row,install,delta,wt]; omega
theorem makeCost (k : Term) (w : Wd) : wt (make w k) = wt k + cost w := by
 induction w generalizing k with
 | nil => simp [make,cost]
 | cons x w ih => rw [make,ih,one,cost]; omega
@[simp] theorem a (w : Wd) : wt (op A w) = 6 + cost w := by
 rw [op,makeCost]; rfl
@[simp] theorem b (w : Wd) : wt (op B w) = 12 + cost w := by
 rw [op,makeCost]; rfl
theorem aux (w : Wd) (k : Term) : wt (cells w k) ≤ wt k + cost w := by
 induction w with
 | nil => simp [cells,cost]
 | cons x w ih => simp only [cells,cell,wt,t,delta,cost]; omega
@[simp] theorem wa : wt a0 = 6 := rfl
@[simp] theorem wb : wt b0 = 12 := rfl
@[simp] theorem wg : wt g0 = 12 := rfl
@[simp] theorem oa (n : Nat) : cost (Indexed.os n) = 18*n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   change cost (a0 :: Indexed.os n) = _
   rw [cost,wa,ih]; omega
@[simp] theorem lb (n : Nat) : cost (ls n) = 24*n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   change cost (b0 :: ls n) = _
   rw [cost,wb,ih]; omega
theorem tileCost (m : Nat) (n : Digit) : cost (tile m n) ≤ 282+42*m := by
 simp [tile,cost,Pn,wire,mid,X,U,give]
 omega
theorem streamCost (m : Nat) (v : List Digit) :
 cost (stream m v) ≤ (282+42*m)*v.length := by
 induction v with
 | nil => simp [stream,cost]
 | cons x v ih =>
   have h := tileCost m x
   unfold stream at *
   rw [List.flatMap_cons,cat,List.length_cons,Nat.mul_succ]
   omega
variable {d n k : Nat}
theorem docsLen (v : List (Update d)) : (docs v).length = (d+1)*v.length := by
 induction v with
 | nil => simp [docs]
 | cons x v ih =>
   unfold docs at *
   rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
   simp [block,Nat.add_comm]
theorem penCost (m : Nat) (v : List Digit) :
 wt (Stride.pen m v) ≤ 6+(318+60*m)*v.length := by
 rw [Stride.pen,a,cat,oa]
 have h := streamCost m v
 grind
theorem lineCost (j : Fin d) (v : List (Update d)) (q : Term) :
 wt (Stride.line j v q) = wt (query j) + wt (ink v) + wt q + 21 := by
 simp only [Stride.line,Rewind144.frame,pack,install,rows,wt,t,T,w]
 omega
def rowBound (d : Nat) := 159+72*d+(318+60*M d)*((d+1)*2)
theorem boundLine (j : Fin d) (v : List (Update d)) (q : Term) (h : v.length ≤ 2) :
 wt (Stride.line j v q) ≤ wt q + rowBound d := by
 have f := penCost (M d) (docs v)
 rw [docsLen] at f
 have e := Nat.mul_le_mul_left (318+60*M d) (Nat.mul_le_mul_left (d+1) h)
 rw [lineCost,ink,query,b,pad,cat,lb]
 have g : cost [g0,b0,b0] = 72 := rfl
 rw [g,rowBound]
 omega
theorem ctrlBound (P : RM.Program n k) (l : List (Fin n)) :
 wt (ctrl (l.flatMap (RM.row P))) ≤ 4 + l.length*(2*rowBound (n+n)) := by
 induction l with
 | nil => simp [ctrl,wt]
 | cons i l ih =>
   rw [List.flatMap_cons,List.length_cons,Nat.succ_mul,RM.row]
   let q := ctrl (l.flatMap (RM.row P))
   change wt q ≤ _ at ih
   cases P i with
   | halt => simp only [List.nil_append]; exact Nat.le_trans ih (by omega)
   | inc j t =>
     have h := boundLine (RM.F i) [RM.jump i t,RM.edit P j 2] q (by simp)
     simp only [List.cons_append,List.nil_append,ctrl]
     apply Nat.le_trans h
     omega
   | test j z t =>
     let v := [RM.jump i t,RM.edit P j 0]
     have h := boundLine (RM.F i) v q (by simp [v])
     have f := boundLine (RM.Z i) [RM.jump i z] (Stride.line (RM.F i) v q) (by simp)
     simp only [List.cons_append,List.nil_append,ctrl]
     apply Nat.le_trans f
     omega
theorem loadLen (c : Store d) (i : Nat) : (RM.loading c i).length = i := by
 induction i <;> simp [RM.loading, *]
theorem clearLen (d i : Nat) : (RM.clearing d i).length = i := by
 induction i <;> simp [RM.clearing, *]
theorem memBound (c : Store d) (h : ∀ i, c i ≤ 1) :
 cost (mem (RM.startLog c)) ≤ (282+42*M d)*((d+1)*(1+M d))+18*(M d+2) := by
 have b : RM.bound c ≤ 1 := by
   have e (l : List Nat) (f : ∀ i ∈ l, i ≤ 1) : l.foldr Nat.max 0 ≤ 1 := by
     induction l with
     | nil => simp
     | cons a r ih =>
       have x := f a (by simp)
       have y := ih (fun z hz => f z (by simp [hz]))
       rw [List.foldr_cons]
       exact Nat.max_le.mpr ⟨x,y⟩
   apply e
   intro i hi
   simp at hi
   obtain ⟨j,rfl⟩ := hi
   exact h j
 rw [mem,tapeV,cat,oa]
 have g := streamCost (M d) (docs (RM.startLog c))
 rw [docsLen,RM.startLog,List.length_append,loadLen,clearLen] at g
 exact Nat.add_le_add_right (Nat.le_trans g (Nat.mul_le_mul_left _
   (Nat.mul_le_mul_left _ (Nat.add_le_add_right b _)))) _
theorem rawBound (r : Table d) (v : List (Update d)) :
 wt (Stride.raw r v) ≤ 27+2*wt (ctrl r)+cost (mem v) := by
 have h := aux (mem v) (cap (ctrl r) S)
 simp only [Stride.raw,Routes60.seed,plain,cells,cap,wt,o,f0,t,s,Head45.d,w] at *
 omega
theorem register (P : RM.Program n k) (q : Fin n) (x : Store k) (h : ∀ i, x i=0) :
 nodes (Bare.E P (q,x)) ≤ 100000 * (n+1)^3 := by
 have f : ∀ i, RM.view P (q,x) i ≤ 1 := by
   intro i
   simp only [RM.view,RM.flag]
   cases RM.watch P i <;> simp [h] <;> split <;> omega
 have g := memBound _ f
 have e := ctrlBound P (List.finRange n)
 rw [List.length_finRange] at e
 have m := rawBound (RM.program P) (RM.startLog (RM.view P (q,x)))
 have u := total (Stride.raw (RM.program P) (RM.startLog (RM.view P (q,x))))
 change nodes (Bare.strip (Seal145.close (Stride.raw (RM.program P) (RM.startLog (RM.view P (q,x)))))) ≤ _
 have c : 2*(27+2*(4+n*(2*rowBound (n+n)))+
    ((282+42*M (n+n))*((n+n+1)*(1+M (n+n)))+18*(M (n+n)+2))) ≤ 100000*(n+1)^3 := by
   unfold rowBound M
   grind
 unfold RM.program at *
 omega
theorem labels (n : Nat) : Tape.size n = 44*n := by
 let f := fun q : Fin n => [false,true].flatMap fun r =>
    [false,true].flatMap fun w => (List.finRange 11).map fun i => (q,r,w,i)
 have a (l : List (Fin n)) : (l.flatMap f).length = 44*l.length := by
   induction l with
   | nil => rfl
   | cons x l ih =>
     rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
     have h : (f x).length = 44 := rfl
     omega
 exact (a (List.finRange n)).trans (by rw [List.length_finRange])
theorem cubic (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 nodes (Loader.E T p x) ≤ 100000 * (44*(n+x.length+1)+1)^3 := by
 have b : ∀ i, (Tape.boundary (Loader.blank n x)).2 i = 0 := by
   intro i; simp [Tape.boundary,Loader.blank,Tape.reg,Tape.number]
 have g := register (Tape.prog (Loader.extend T p x))
    (Tape.boundary (Loader.blank n x)).1 (Tape.boundary (Loader.blank n x)).2 b
 change _ ≤ 100000 * (44*Loader.count n x+1)^3
 rw [← labels (Loader.count n x)]
 exact g
theorem U4 (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 nodes (Loader.E T p x) ≤ 100000 * (44*(n+x.length+1)+1)^3 ∧
 (Tape.stops T (Contract.input p x) ↔
 ∃ k y, Bare.orbit (Loader.E T p x) k = some y ∧ Contract.hit y) :=
 ⟨cubic T p x,Loader.U4 T p x⟩
#print axioms cubic
#print axioms U4
#check U4
end SizeH
