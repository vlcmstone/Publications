import TransferClosed
import Reenter135
namespace Depth136
open Head45 Head45.Term Return47 Routes60 Dir Indexed Bank49 Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x : Term} {l r : Wd}
def F := op A [P]
def block (b : Bool) : Wd := if b then [a0,P] else Indexed.os 3
def push (b : Bool) := if b then F else give 3
def put (b : Bool) := wire 4 [push b] :: ls 3
def pen (b : Bool) := sender 3 4 0 [push b]
theorem mirror : Mirror 4 [F] := by
 intro u p q l r h
 have e := la (left (i:=A) (w:=[a0]) (rightStep (i:=A) (w:=[P]) h))
 exact lb (ra (lb (la (rightStep (i:=A) (w:=[a0]) (lb (ra (lb e)))))))
theorem pay : Wire.Pay 3 0 [F] := by
 intro u p q l r h
 have e := la (left (i:=A) (w:=[a0]) (left (i:=A) (w:=[P]) h))
 exact ra (lb (la (rightStep (i:=A) (w:=[a0]) (lb (ra (lb e))))))
theorem write (b : Bool) (g : Go u (pen b) x) (h : Left p l x) (k : Right q r x) :
 At u p q A l (put b ++ r) := by
 cases b
 · exact Wire.write (Wire.giveMirror 3) (Wire.givePay 3) g h k
 · exact Wire.write mirror pay g h k

theorem fetchOne (b : Bool) (h : Walk u p q B l (put b ++ r)) :
 Walk u p q B (push b :: l) r := by
 cases b
 · exact load 3 true h
 · have j := takeB (i:=B) (w:=mid 4 [F]) (r:=ls 3 ++ r) h
   have e := ao (takeA (i:=A) (w:=[a0]) (takeB (i:=A) (w:=[P]) (drain 4 j)))
   exact drain 3 (al (bo (al (ao (takeB (i:=A) (w:=[a0]) (al (bo (al e))))))))
theorem insert (b : Bool) (h : Walk u p q A (push b::l) r) :
 Walk u p q A l (block b ++ r) := by
 cases b
 · exact zeros 3 (takeA (i:=A) (w:=Indexed.os 3) h)
 · exact ao (takeA (i:=A) (w:=[a0]) (takeA (i:=A) (w:=[P]) h))
def storeBits (w : Bits) := w.reverse.flatMap put
def pile (w : Bits) := w.reverse.flatMap block
theorem loadAll (w : Bits) (h : Walk u p q B l (storeBits w ++ r)) :
 Walk u p q B (w.map push ++ l) r := by
 induction w generalizing r with
 | nil => exact h
 | cons b w ih =>
   rw [storeBits,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc] at h
   exact fetchOne b (ih h)
theorem play (w : Bits) (h : Walk u p q A (w.map push ++ l) r) :
 Walk u p q A l (pile w ++ r) := by
 induction w generalizing r with
 | nil => exact h
 | cons b w ih =>
   rw [pile,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
   exact ih (insert b h)
theorem dropOne (b : Bool) (h : Walk u p q A (ls 3 ++ l) (block b ++ r)) :
 Walk u p q A l r := by
 cases b
 · exact bo (al (bo (al (bo (al h)))))
 · exact bo (al (ao (takeB (i:=A) (w:=[a0]) (al (bo (al h))))))
theorem dropAll (w : Bits) (h : Walk u p q A (ls (3*w.length) ++ l) (pile w ++ r)) :
 Walk u p q A l r := by
 induction w generalizing r l with
 | nil => exact h
 | cons b w ih =>
   rw [pile,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
     List.length_cons,Nat.mul_succ,ls,addLs,List.append_assoc] at h
   exact dropOne b (ih h)
def extra (b : Bool) : Wd := if b then [a0] else []
theorem sample (b : Bool) (h : Walk u p q A ([b0,g0,b0,b0] ++ l) (block b ++ r)) :
 Walk u p q A l (extra b ++ r) := by
 cases b
 · have j := takeA (i:=C) (w:=[]) (bo (al h))
   exact bo (al (bo (al (see (i:=A) (w:=[]) j))))
 · have j := takeA (i:=C) (w:=[]) (bo (al h))
   exact ao (takeB (i:=A) (w:=[a0]) (al (bo (al (ao (see (i:=A) (w:=[a0]) j))))))
theorem shift (b : Bool) (h : Walk u p q A (ls 3 ++ l) (a0 :: (block b ++ r))) :
 Walk u p q A l (a0::r) := by
 cases b
 · exact bo (al (bo (al (bo (al h)))))
 · exact ao (takeB (i:=A) (w:=[a0]) (al (bo (al (bo (al h))))))
theorem finish (w : Bits) (b : Bool) (h : Walk u p q A (ls (3*w.length) ++ l) (extra b ++ (pile w ++ r))) :
 Walk u p q A l (extra b ++ r) := by
 cases b
 · exact dropAll w h
 · induction w generalizing r l with
   | nil => exact h
   | cons c w ih =>
     rw [pile,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,
       List.length_cons,Nat.mul_succ,ls,addLs,List.append_assoc] at h
     exact shift c (ih h)
def ask (i j : Nat) := ls (3*j) ++ ([b0,g0,b0,b0] ++ ls (3*i))
theorem lookup (v w : Bits) (b : Bool)
 (h : Walk u p q A (ask v.length w.length ++ l) (pile (v++[b]++w) ++ r)) :
 Walk u p q A l (extra b ++ r) := by
 rw [ask,List.append_assoc,List.append_assoc,pile,List.reverse_append,List.reverse_append,
   List.flatMap_append,List.flatMap_append,List.reverse_singleton,List.flatMap_singleton,
   List.append_assoc,List.append_assoc] at h
 exact finish v b (sample b (dropAll w h))
#print axioms lookup
def scan (i j : Nat) := op B (ask i j ++ [b0])
def mem (a : Bits) := storeBits a ++ [a0]
def Live (q p : Term) (a : Bits) (x : Term) := Next x q ∧ Right (cap p S) (mem a) x
variable {v w : Bits} {b : Bool}
theorem viaRead (j : Follow x q) (h : Right (cap p S) (mem (v++[b]++w)) x) :
 ∃ z, Go (scan v.length w.length ⬝ x) q (if b then t z else rho p S z) := by
 have d0 : Stored q [] x := j
 have k := execOp (i:=B) (w:=ask v.length w.length ++ [b0]) (show Go (scan v.length w.length ⬝ x)
   (scan v.length w.length) x from ⟨0,fun _ => ⟨_,rfl⟩⟩) d0 h
 simp only [List.append_nil,List.append_assoc,List.singleton_append] at k
 simp only [ask,List.append_assoc,List.cons_append,List.nil_append] at k
 have f := drain (3*v.length) (bl (bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) (bl (drain (3*w.length) k))))))
 have f : Walk (scan v.length w.length ⬝ x) q (cap p S) B (ask v.length w.length ++ [b0]) (b0::mem (v++[b]++w)) := by simpa only [ask,List.append_assoc,List.cons_append,List.nil_append] using f
 have a := al (lookup v w b (l:=[b0]) (r:=[]) (play (v++[b]++w) (bo (loadAll (v++[b]++w) (r:=[a0]) (bl f)))))
 cases b
 · obtain ⟨y,c,l1,r1⟩ := a
   have d1 : Via y (cap p S) := r1
   obtain ⟨z,t1⟩ := bank p S 0 y
   exact ⟨z,((c.thenGo (d1.rd y)).thenGo t1).thenGo (l1.extra _ _)⟩
 · obtain ⟨y,c,l1,_⟩ := bo a
   exact ⟨y,c.thenGo (l1.normal y)⟩
theorem read (h : Right (cap p S) (mem (v++[b]++w)) x) :
 ∃ z, Go (scan v.length w.length ⬝ x) x (if b then t z else rho p S z) :=
 viaRead ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩ h
def command (f : Bool → Bool) (i j : Nat) :=
 Feedback.branch (scan i j) (pen (f false)) (pen (f true))
theorem safe (b : Bool) (x : Term) : Feedback.Safe (pen b) x := by
 cases b
 · exact Wire.safe (Wire.giveMirror 3) (Wire.givePay 3) x
 · exact Wire.safe mirror pay x
theorem commit (f : Bool → Bool) (h : Live p p (v++[b]++w) x) :
 ∃ z i, 12 ≤ i ∧ Pre i (command f v.length w.length ⬝ x) p (t z) ∧
   Live p p ((v++[b]++w)++[f b]) z := by
 obtain ⟨z,k⟩ := read (v:=v) (w:=w) (b:=b) (passR (Feedback.via (pen (f false)) (pen (f true)) _) h.2)
 have eq : (if b then t z else rho p S z) = (if !b then rho p S z else t z) := by cases b <;> rfl
 rw [eq] at k
 obtain ⟨y,n,g,d,j,e⟩ := Feedback.timedChoice (scan v.length w.length) (pen (f false))
   (pen (f true)) x p S z (!b) h.1 k (safe _ _)
 rw [show (if !b then pen (f false) else pen (f true)) = pen (f b) by cases b <;> rfl] at d
 obtain ⟨u,c,l1,r1⟩ := write (f b) (show Go (pen (f b) ⬝ y) (pen (f b)) y from ⟨0,fun _ => ⟨_,rfl⟩⟩)
   (show Left p [] y from j) (passR e h.2)
 obtain ⟨m,e1⟩ := c.thenGo (l1 u)
 refine ⟨u,n+m,by omega,Preserve.timed d e1,l1,?_⟩
 rw [mem,storeBits,List.reverse_append,List.flatMap_append,List.reverse_singleton,List.flatMap_singleton,List.append_assoc]
 exact r1
#print axioms commit
def stopTest (c : Term) := Feedback.branch c a0 (Reflection.flag 0)
def monitor (c : Term) := perm (stopTest c)
def route (c : Term) (b : Bool) := if b then Reflection.flag 0 else monitor c
def Armed (c : Term) (a : Wd) (x : Term) := Next x (monitor c) ∧ Right (cap (monitor c) S) a x
variable {c0 : Term} {data0 : Wd}
def Reads (c : Term) (a : Wd) (b : Bool) := ∀ {p y : Term}, Right (cap p S) a y → ∃ z, Go (c ⬝ y) y (if b then t z else rho p S z)
theorem watch (ok : Reads c0 data0 b) (h : Armed c0 data0 x) :
 ∃ z i, 15 ≤ i ∧ Pre i (monitor c0 ⬝ t x) (route c0 b) (if b then z else t z) ∧
   Armed c0 data0 z := by
 let m := monitor c0
 let arg := relay x
 have back : Next arg m := fun a => (show Go (relay x ⬝ t a) x (t a) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 a)
 have v1 : Via arg x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
 have r := passR v1 h.2
 obtain ⟨z,k⟩ := ok (passR (Feedback.via a0 (Reflection.flag 0) _) r)
 rw [show (if b then t z else rho m S z) = (if !b then rho m S z else t z) by cases b <;> rfl] at k
 have sa : Feedback.Safe a0 arg := fun y _ => ⟨y,3,fun _ => ⟨_,rfl⟩⟩
 obtain ⟨y,n,g,d,j,e⟩ := Feedback.timedChoice c0 a0 (Reflection.flag 0) arg m S z (!b) back k sa
 have s : Pre 3 (monitor c0 ⬝ t x) (stopTest c0) arg := fun _ => ⟨_,rfl⟩
 cases b
 · have a : Go (a0 ⬝ y) y (t y) := ⟨3,fun _ => ⟨_,rfl⟩⟩
   obtain ⟨i,u⟩ := a.thenGo (j y)
   exact ⟨y,3+(n+i),by omega,Preserve.timed s (Preserve.timed d u),j,passR e r⟩
 · exact ⟨y,3+n,by omega,Preserve.timed s d,j,passR e r⟩
theorem exactBit (ok : Reads c0 data0 b) {i : Nat} (s : Pre i u (monitor c0) (t x))
 (h : Armed c0 data0 x) :
 Strict.hits (Reflection.target 0) (spine u []) ↔ b = true := by
 cases b
 · have loop (n : Nat) : ∃ z k, n ≤ k ∧ Pre k u (monitor c0) (t z) ∧
     Armed c0 data0 z := by
     induction n with
     | zero => exact ⟨x,i,by omega,s,h⟩
     | succ n ih =>
       obtain ⟨z,k,hk,e,j⟩ := ih
       obtain ⟨y,m,g,d,r⟩ := watch ok j
       exact ⟨y,k+m,by omega,Preserve.timed e d,r⟩
   have ret : Reflection.Returns u := by
     intro n
     obtain ⟨y,k,g,d,_⟩ := loop (n+1)
     obtain ⟨l,e⟩ := d []
     refine ⟨k,_,g,e,?_⟩
     rintro ⟨_,j⟩
     change Reflection.Safe ((S ⬝ _) :: _ :: t y :: l) at j
     cases j with
     | main a _ _ => exact (Reflection.notSingle a).2 _ rfl
   exact ⟨fun a => (Reflection.exclude ret 0 ((Reflection.exact (Reflection.rigid 0)).mpr a)).elim,by simp⟩
 · obtain ⟨y,k,_,d,_⟩ := watch ok h
   obtain ⟨l,e⟩ := Preserve.timed s d []
   exact ⟨fun _ => rfl,fun _ => ⟨i+k,_,e,rfl,y::l,rfl⟩⟩

def input (f : Bool → Bool) (i j : Nat) (a : Bits) :=
 let m := monitor (scan a.length 0)
 command f i j ⬝ plain m (cells (mem a) (cap m S))
theorem answer (f : Bool → Bool) (v w : Bits) (b : Bool) :
 Strict.hits (Reflection.target 0) (spine (input f v.length w.length (v++[b]++w)) []) ↔ f b = true := by
 let a := v++[b]++w
 let m := monitor (scan a.length 0)
 have h : Live m m a (plain m (cells (mem a) (cap m S))) :=
    ⟨plainT _ _,passR (plainVia _ _) (by
      have j := pushR (mem a) (show Right (cap m S) [] (cap m S) from ident _)
      simpa using j)⟩
 obtain ⟨z,i,g,d,r⟩ := commit (v:=v) (w:=w) (b:=b) f h
 have ok : Reads (scan a.length 0) (mem (a++[f b])) (f b) := by
   intro p y e
   exact read (v:=a) (b:=f b) (w:=[]) (by simpa using e)
 exact exactBit ok d r
#print axioms answer
open Rank in
theorem pure (f : Bool → Bool) (i j : Nat) (a : Bits) : Closed (input f i j a) := by
 have cg : Closed P := cleanOp A (clOs _)
 have cp (b : Bool) : Closed (push b) := by
   cases b
   · exact cleanOp A (clOs _)
   · exact cleanOp A (by simp [cg])
 have cw (b : Bool) : Closed (wire 4 [push b]) := cleanOp B (by simp [mid,cp])
 have ce (b : Bool) : Closed (pen b) := cleanOp A (by simp [Grove.payload,cw])
 have cs (k m : Nat) : Closed (scan k m) := cleanOp B (by simp [ask])
 have ct : Closed (Reflection.flag 0) := by simp [Reflection.flag,Reflection.A,Reflection.F,Reflection.mark,Closed]
 have cc : Closed (command f i j) := by
   simp [command,Feedback.branch,rows,pack,install,Head45.w,Closed,ce,cs,T]
 have cm : Closed (monitor (scan a.length 0)) := by
   simp [monitor,stopTest,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,ct,cs,T]
 have cb : Closed (cap (monitor (scan a.length 0)) S) := by simp [cap,d,s,t,Head45.w,Closed,cm]
 have ls1 (l : Bits) : Clean (l.flatMap put) := by
   induction l <;> simp [put, *]
 have z (l : Wd) (h : Clean l) : Closed (cells l (cap (monitor (scan a.length 0)) S)) := by
   induction l with
   | nil => exact cb
   | cons g l ih =>
     rw [clCons] at h
     simp [cells,cell,delta,t,Closed,h.1,ih h.2]
 have t1 := z (mem a) (by simp [mem,storeBits,ls1])
 simp [input,plain,t,Closed,cc,cm,t1]
#print axioms pure
def observes (i j : Nat) (a : Bits) :=
 Strict.hits (Reflection.target 0) (spine (input id i j a) [])
theorem indexed (v w : Bits) (b : Bool) :
 observes v.length w.length (v++[b]++w) ↔ b = true := answer id v w b

theorem injective (a c : Bits) (eq : a.length = c.length)
 (h : ∀ i j, i+j+1 = a.length → (observes i j a ↔ observes i j c)) : a = c := by
 apply List.ext_getElem eq
 intro i ha hc
 have decomp (d : Bits) (he : d.length = a.length) (hd : i < d.length) :
     observes i (a.length-(i+1)) d ↔ d[i] = true := by
   have e := indexed (d.take i) (d.drop (i+1)) d[i]
   have ed : d.length = a.length → _ := fun (he : d.length = a.length) => by
     rw [List.length_take,Nat.min_eq_left (by omega : i ≤ d.length),List.length_drop,he,
       List.append_assoc,List.singleton_append,List.getElem_cons_drop (by omega : i < d.length),
       List.take_append_drop] at e
     exact e
   exact ed (by omega)
 have e := (decomp a rfl ha).symm.trans ((h i _ (by omega)).trans (decomp c eq.symm hc))
 cases ha1 : a[i] <;> cases hc1 : c[i] <;> simp_all
#print axioms injective
-- The same read with a fixed scanner and writable unary requests.
def requests (i j : Nat) :=
 List.replicate (3*i+1) (wire 0 [b0]) ++ [wire 0 RestoreLog.dec] ++
 List.replicate (3*j+1) (wire 0 [b0])
theorem many (k : Nat)
 (h : Walk u p q B l (List.replicate k (wire 0 [b0]) ++ r)) :
 Walk u p q B (ls k ++ l) r := by
 induction k generalizing l with
 | zero => exact h
 | succ k ih =>
   rw [ls,List.replicate_succ',List.append_assoc]
   exact ih (bl (takeB (i:=B) (w:=[b0]) h))
theorem address (i j : Nat) (h : Walk u p q B l (requests i j ++ r)) :
 Walk u p q B (ask i j ++ l) r := by
 simp only [requests,List.append_assoc,List.singleton_append] at h
 have a := many (3*i+1) h
 have z := many (3*j+1) (bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) (takeB (i:=B) (w:=RestoreLog.dec) a))))
 rw [show ls (3*i+1) = b0::ls (3*i) from rfl,show ls (3*j+1) = ls (3*j) ++ [b0] from List.replicate_succ'] at z
 simpa only [ask,RestoreLog.dec,List.append_assoc,List.cons_append,List.nil_append] using z

theorem fixedRead (h : Right (cap p S) (requests v.length w.length ++ mem (v++[b]++w)) x) :
 ∃ z, Go (loan 1 ⬝ x) x (if b then t z else rho p S z) := by
 have d0 : Stored x [] x := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
 have k := bl (execOp (i:=B) (w:=[b0]) (show Go (loan 1 ⬝ x) (loan 1) x from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) d0 h)
 have f := address v.length w.length k
 have a := al (lookup v w b (l:=[b0]) (r:=[]) (play (v++[b]++w) (bo (loadAll (v++[b]++w) (r:=[a0]) f))))
 cases b
 · obtain ⟨y,c,l1,r1⟩ := a
   have d1 : Via y (cap p S) := r1
   obtain ⟨z,t1⟩ := bank p S 0 y
   exact ⟨z,((c.thenGo (d1.rd y)).thenGo t1).thenGo (l1.extra _ _)⟩
 · obtain ⟨y,c,l1,_⟩ := bo a
   exact ⟨y,c.thenGo (l1.normal y)⟩
#print axioms fixedRead

def fixedSeed (i j : Nat) (a : Bits) :=
 let m := monitor (loan 1)
 Routes60.seed m (cap m S) [] (requests i j ++ mem a)
theorem fixedAnswer (v w : Bits) (b : Bool) :
 Strict.hits (Reflection.target 0) (spine (fixedSeed v.length w.length (v++[b]++w)) []) ↔ b = true := by
 let m := monitor (loan 1)
 let r := requests v.length w.length ++ mem (v++[b]++w)
 have ok : Reads (loan 1) r b := by intro p y k; exact fixedRead (v:=v) (w:=w) (b:=b) k
 obtain ⟨x,g,k,j⟩ := start m (cap m S) [] r
 obtain ⟨n,d⟩ := g.thenGo (k x)
 exact exactBit ok d ⟨k,j⟩
open Rank in
theorem pureFixed (i j : Nat) (a : Bits) : Closed (fixedSeed i j a) := by
 have cg : Closed P := cleanOp A (clOs _)
 have cp (b : Bool) : Closed (push b) := by
   cases b
   · exact cleanOp A (clOs _)
   · exact cleanOp A (by simp [cg])
 have cw (b : Bool) : Closed (wire 4 [push b]) := cleanOp B (by simp [mid,cp])
 have ct : Closed (Reflection.flag 0) := by simp [Reflection.flag,Reflection.A,Reflection.F,Reflection.mark,Closed]
 have cl : Closed (loan 1) := cleanOp B (clLs _)
 have cm : Closed (monitor (loan 1)) := by
   simp [monitor,stopTest,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,ct,cl,T]
 have cb : Closed (cap (monitor (loan 1)) S) := by simp [cap,d,s,t,Head45.w,Closed,cm]
 have ls1 (l : Bits) : Clean (l.flatMap put) := by
   induction l <;> simp [put, *]
 have z (l : Wd) (h : Clean l) : Closed (cells l (cap (monitor (loan 1)) S)) := by
   induction l with
   | nil => exact cb
   | cons g l ih =>
     rw [clCons] at h
     simp [cells,cell,delta,t,Closed,h.1,ih h.2]
 have wb : Closed (wire 0 [b0]) := cleanOp B (by simp [mid])
 have wg : Closed (wire 0 RestoreLog.dec) := cleanOp B (by simp [mid,RestoreLog.dec])
 have wc (n : Nat) : Clean (List.replicate n (wire 0 [b0])) := by
   induction n <;> simp [List.replicate_succ, *]
 have t1 := z (requests i j ++ mem a) (by simp [mem,storeBits,ls1,requests,wc,wg])
 simp [fixedSeed,Routes60.seed,plain,t,o,f0,Closed,cells,cm,t1]
#print axioms fixedAnswer
#print axioms pureFixed
def tailTerm (a : Bits) := cells (mem a) (cap (monitor (loan 1)) S)
def reaches (x : Term) := Strict.hits (Reflection.target 0) (spine x [])
variable {α : Type}
def Stable (label : Term → α) := ∀ x y, label x = label y → ∀ u, label (u ⬝ x) = label (u ⬝ y)
theorem propagate {label : Term → α} (g : Stable label) (l : Wd)
 (h : label x = label u) : label (cells l x) = label (cells l u) := by
 induction l with
 | nil => exact h
 | cons z l ih => exact g _ _ (g _ _ (g _ _ ih _) _) _
theorem distinguish {label : Term → α} (g : Stable label)
 (correct : ∀ a c, Closed a → Closed c → label a = label c → (reaches a ↔ reaches c))
 (a c : Bits) (e : a.length = c.length) (h : label (tailTerm a) = label (tailTerm c)) : a = c := by
 apply List.ext_getElem e
 intro i ha hc
 let j := a.length-(i+1)
 have seeAt (d : Bits) (he : d.length = a.length) (hd : i < d.length) :
     reaches (fixedSeed i j d) ↔ d[i] = true := by
   have r := fixedAnswer (d.take i) (d.drop (i+1)) d[i]
   rw [List.length_take,Nat.min_eq_left (by omega : i ≤ d.length),List.length_drop,he,
       List.append_assoc,List.singleton_append,List.getElem_cons_drop (by omega : i < d.length),
       List.take_append_drop] at r
   exact r
 have cat (l : Wd) (d : Bits) : cells (l++mem d) (cap (monitor (loan 1)) S) = cells l (tailTerm d) := by
   induction l with
   | nil => rfl
   | cons z l ih => simp only [List.cons_append,cells,ih]
 have k : label (fixedSeed i j a) = label (fixedSeed i j c) := by
   simp only [fixedSeed,Routes60.seed,cat]
   exact g _ _ (g _ _ (g _ _ (propagate g (requests i j) h) _) _) _
 have t1 := (seeAt a rfl ha).symm.trans ((correct _ _ (pureFixed _ _ _) (pureFixed _ _ _) k).trans (seeAt c e.symm hc))
 cases ha1 : a[i] <;> cases hc1 : c[i] <;> simp [ha1,hc1] at t1 ⊢
def words : Nat → List Bits
 | 0 => [[]]
 | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)
theorem size (n : Nat) : (words n).length = 2^n := by
 induction n <;> simp [words,Nat.pow_succ,Nat.mul_two, *]
theorem width (n : Nat) (a : Bits) (h : a ∈ words n) : a.length = n := by
 induction n generalizing a with
 | zero => simp [words] at h; simp [h]
 | succ n ih =>
   simp only [words,List.mem_append,List.mem_map] at h
   rcases h with ⟨l,b,rfl⟩|⟨l,b,rfl⟩ <;> simp [ih _ b]
theorem allDistinct (n : Nat) : (words n).Nodup := by
 induction n with
 | zero => simp [words]
 | succ n ih =>
   rw [words,List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
   refine ⟨ih.imp (by simp),ih.imp (by simp),?_⟩
   intro a h b k
   obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
   obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
   simp
theorem lowerBound {label : Term → α} (g : Stable label)
 (correct : ∀ a c, Closed a → Closed c → label a = label c → (reaches a ↔ reaches c))
 (n : Nat) (pool : List α) (full : ∀ a ∈ words n, label (tailTerm a) ∈ pool) :
 2^n ≤ pool.length := by
 let key := fun a => label (tailTerm a)
 have nd : ((words n).map key).Nodup := by
   rw [List.Nodup,List.pairwise_map]
   apply (allDistinct n).imp_of_mem
   intro a c ha hc ne eq
   exact ne (distinguish g correct a c ((width n a ha).trans (width n c hc).symm) eq)
 have h : (words n).map key ⊆ pool := by
   intro a ha
   obtain ⟨w,e,rfl⟩ := List.mem_map.mp ha
   exact full w e
 simpa [size] using nd.length_le_of_subset h
#print axioms lowerBound
theorem noFinite {label : Term → α} (g : Stable label) (pool : List α)
 (full : ∀ a, label (tailTerm a) ∈ pool) :
 ¬ (∀ a c, Closed a → Closed c → label a = label c → (reaches a ↔ reaches c)) := by
 intro correct
 have h := lowerBound g correct pool.length pool (fun a _ => full a)
 have bigger (n : Nat) : n < 2^n := by
   induction n with
   | zero => decide
   | succ n ih => rw [Nat.pow_succ]; omega
 exact Nat.not_lt_of_ge h (bigger _)
theorem regression (k : Nat) (b : Bool) :
 reaches (fixedSeed 0 (k+2) (b::false::true::List.replicate k true)) ↔ b = true := by
 simpa [reaches] using fixedAnswer [] (false::true::List.replicate k true) b
#print axioms noFinite
#print axioms regression
end Depth136
