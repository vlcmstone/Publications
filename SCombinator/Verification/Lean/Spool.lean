import Resume
import Rank
namespace Spool
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi Branch
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
abbrev Job := Bool × Bits
def body : Bits → Wd
 | [] => []
 | b::w => L (rails [false,b]) ++ body w
def block (v : Bits) := op B (body v)
def ctrl (b : Bool) := if b then g0 else b0
def tape : List Job → Wd
 | [] => []
 | (b,v)::xs => tape xs ++ [ctrl b,block v]
def expand : List Job → Bits
 | [] => []
 | (b,v)::xs => v ++ (if b then v else []) ++ expand xs
variable {u p q : Term} {l r : Wd}
theorem cat (v w : Bits) : body (v++w) = body v ++ body w := by
  induction v <;> simp [body, *,List.append_assoc]
theorem frameCat (v w : Bits) : body v ++ L (data w) = L (data (v++w)) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [body,List.append_assoc,ih]
    cases b <;> rfl
theorem clearBody (v : Bits) (a : At u p q B l (body v ++ r)) : At u p q B l r := by
  induction v with
  | nil => exact a
  | cons b v ih =>
    rw [body,List.append_assoc] at a
    have one (d : Bool) {r : Wd} (s : At u p q B l (L (rails [d]) ++ r)) : At u p q B l r := by
      cases d
      · exact rb (cb (rg (rb s)))
      · exact rb (rb (cb (rg s)))
    apply ih
    apply one b
    apply one false
    cases b <;> exact a
theorem single (v : Bits) (a : At u p q B l (block v::r)) :
    At u p q B (body v ++ l) r :=
  clearBody v (rightStep (i:=B) (w:=body v) a)
theorem fire (b : Bool) (v : Bits) (a : At u p q B l (ctrl b::block v::r)) :
    At u p q B (body (v ++ if b then v else []) ++ l) r := by
  cases b
  · simpa [body] using single v (rb a)
  · rw [cat,List.append_assoc]
    exact single v (clearBody v (retain (i:=B) (w:=body v) (rg a)))
theorem produce (xs : List Job) (a : At u p q B l (tape xs ++ r)) :
    At u p q B (body (expand xs) ++ l) r := by
  induction xs generalizing r with
  | nil => exact a
  | cons x xs ih =>
    obtain ⟨b,v⟩ := x
    rw [tape,List.append_assoc] at a
    rw [expand,cat,List.append_assoc]
    exact fire b v (ih a)
def query (z : Bits) := Branch.R (data z).length (data z)
def init (xs : List Job) (w z : Bits) := Routes60.seed (flag 1) (flag 0)
  (b0::L (data w)) (tape xs ++ a0::query z)
theorem ready (xs : List Job) (w z : Bits) :
    At (init xs w z) (flag 1) (flag 0) A (L (data (expand xs ++ w))) (query z) := by
  rw [← frameCat]
  exact ra (produce xs (lb (start _ _ _ _)))
theorem head (xs : List Job) (w z : Bits) (r : W) :
    Hit Steps (target (if expand xs ++ w = z then 1 else 0)) (plug (init xs w z) r) := by
  have a := ready xs w z
  split <;> rename_i h
  · rw [h] at a
    obtain ⟨x,⟨_,g⟩,_⟩ := Branch.equal (k:=(data z).length) (data z) a
    obtain ⟨l,v⟩ := g r
    have j := sound v
    rw [treeSp,treeSp] at j
    exact ⟨t x::l,j⟩
  · obtain ⟨x,⟨_,g⟩,_⟩ := Branch.different _ z h (Nat.le_refl _) a
    obtain ⟨l,v⟩ := g r
    have j := sound v
    rw [treeSp,treeSp] at j
    exact ⟨d x::l,j⟩
theorem output (xs : List Job) (w z : Bits) (r : W) :
    Hit Serial (target 1) (plug (init xs w z) r) ↔ expand xs ++ w = z := by
  have t := head xs w z r
  rw [serialHit (rigid 1)]
  constructor
  · intro h
    have f := unique ((reflectHit (rigid _)).mpr h) ((reflectHit (rigid _)).mpr t)
    split at f
    · assumption
    · contradiction
  · intro h
    simp only [h, ↓reduceIte] at t
    exact t
open Rank in
theorem closed (xs : List Job) (w z : Bits) : Closed (init xs w z) := by
  have ll (v : Bits) : Clean (L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (ask b ++ L v)
      cases b <;> simp [ask,ih]
  have bb (v : Bits) : Clean (body v) := by
    induction v <;> simp [body, *]
  have tt (ys : List Job) : Clean (tape ys) := by
    induction ys with
    | nil => exact clNil
    | cons x ys ih =>
      obtain ⟨b,v⟩ := x
      have t : Closed (block v) := cleanOp B (bb v)
      cases b <;> simp [tape,ctrl,t,ih]
  have rr (k : Nat) (v : Bits) : Clean (Branch.R k v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      have t : Closed (loan k) := cleanOp B (clLs _)
      change Clean (slot k b ++ Branch.R k v)
      cases b <;> simp [slot,t,ih]
  have m (v : Wd) (x : Term) (hx : Closed x) (h : Clean v) : Closed (cells v x) := by
    induction v with
    | nil => exact hx
    | cons b v ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have a := m (b0::L (data w)) (flag 1) (by trivial) (by simp [ll])
  have b := m (tape xs ++ a0::query z) (flag 0) (by trivial) (by simp [tt,query,rr])
  simp [init,Routes60.seed,plain,t,o,f0,Closed,a,b]
#print axioms closed
#print axioms produce
#print axioms output
theorem appendJobs (xs ys : List Job) : tape (xs++ys) = tape ys ++ tape xs := by
  induction xs with
  | nil => simp [tape]
  | cons x xs ih => obtain ⟨b,v⟩ := x; simp [tape,ih,List.append_assoc]
theorem appendWords (xs ys : List Job) : expand (xs++ys) = expand xs ++ expand ys := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih => obtain ⟨b,v⟩ := x; simp [expand,ih,List.append_assoc]
def codeJobs : Bits → List Job
 | [] => []
 | b::w => (b,[false])::(false,[true])::codeJobs w
def code (w : Bits) := expand (codeJobs w)
theorem faithful (w z : Bits) : code w = code z ↔ w = z := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => simp
    | cons b z => cases b <;> simp [code,codeJobs,expand]
  | cons b w ih =>
    unfold code at ih
    cases z with
    | nil => cases b <;> simp [code,codeJobs,expand]
    | cons c z => cases b <;> cases c <;> simp [code,codeJobs,expand,ih]
theorem appendTest (old v z : Bits) (r : W) :
    Hit Serial (target 1) (plug (init (codeJobs old ++ codeJobs v) [] (code z)) r) ↔ old ++ v = z := by
  have cat (x : Bits) : codeJobs (x++v) = codeJobs x ++ codeJobs v := by
    induction x <;> simp [codeJobs, *]
  rw [output,List.append_nil,← cat]
  exact faithful _ _
#print axioms appendTest
end Spool
