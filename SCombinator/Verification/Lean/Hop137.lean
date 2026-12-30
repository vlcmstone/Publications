import Depth136
namespace Hop137
open Head45 Head45.Term Return47 Routes60 Dir Indexed Bank49 Grove DoubleLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x : Term} {l r : Wd} {m k n : Nat}
def drum (m k : Nat) := Indexed.os (m-k) ++ give k :: Indexed.os (m-k)
def pulse (m k : Nat) := op A (drum m k)
def block (m k : Nat) := Indexed.os m ++ give k :: Indexed.os (m-k)
def cost (m : Nat) := m + 1 + m
def record (m k : Nat) := wire (cost m + 1) [pulse m k] :: ls (cost m)
def pen (m k : Nat) := sender (cost m) (cost m + 1) 0 [pulse m k]
theorem catO (i j : Nat) (r : Wd) : Indexed.os i ++ (Indexed.os j ++ r) = Indexed.os (i+j) ++ r := by
 rw [← List.append_assoc,Indexed.os,Indexed.os,Indexed.os,addLs]
theorem catL (i j : Nat) (l : Wd) : ls (i+j) ++ l = ls i ++ (ls j ++ l) := by
 rw [ls,addLs,List.append_assoc]
theorem expand (h : k ≤ m) (a : Walk u p q A (drum m k ++ l) (drum m k ++ r)) :
 Walk u p q A l (block m k ++ r) := by
 simp only [drum,List.append_assoc,List.cons_append] at a
 have f := zeros (m-k) (zeros k (takeA (i:=A) (w:=Indexed.os k) (zeros (m-k) a)))
 rw [catO,show k+(m-k) = m by omega] at f
 simpa only [block,List.append_assoc,List.cons_append] using f
theorem ordinary (n : Nat) (a : Walk u p q A (ls n ++ l) (Indexed.os n ++ r)) :
 Walk u p q A l r := by
 induction n with
 | zero => exact a
 | succ n ih => exact ih (bo (al a))
theorem clear (h : k ≤ m) (a : Walk u p q A (ls (cost m) ++ l) (block m k ++ r)) :
 Walk u p q A l r := by
 rw [cost,Nat.add_assoc,catL,block,List.append_assoc,List.cons_append] at a
 have f := ordinary m a
 rw [Nat.add_comm 1 m] at f
 have e := zeros k (takeB (i:=A) (w:=Indexed.os k) (al f))
 rw [catO,show k+(m-k)=m by omega] at e
 exact ordinary m e
theorem fetch (h : k ≤ m) (a : Walk u p q B l (record m k ++ r)) :
 Walk u p q B (pulse m k::l) r := by
 have b := takeB (i:=B) (w:=mid (cost m+1) [pulse m k]) (r:=ls (cost m) ++ r) a
 simp only [mid,List.append_assoc,List.singleton_append] at b
 have f := expand h (takeB (i:=A) (w:=drum m k) (drain (cost m+1) b))
 rw [show ls (cost m+1) = ls (cost m) ++ [b0] from List.replicate_succ',List.append_assoc] at f
 exact drain (cost m) (al (clear h f))
def tick (m : Nat) := ls m ++ g0::ls (m+2)
def step (n k : Nat) := if n=0 then k-1 else n-1
theorem hop (hk : 0 < k) (h : k ≤ m) (hn : n ≤ m)
 (a : Walk u p q A (tick m ++ l) (Indexed.os n ++ (block m k ++ r))) :
 Walk u p q A l (Indexed.os (step n k) ++ r) := by
 simp only [tick,block,List.append_assoc,List.cons_append] at a
 rw [catO,Nat.add_comm n m,← catO] at a
 have f := takeA (i:=C) (w:=[]) (ordinary m a)
 cases n with
 | zero =>
   have j := zeros k (RestoreLog.see (i:=A) (w:=Indexed.os k) f)
   rw [show m+2=k+((m+1-k)+1) by omega,catL] at j
   have e := zeros k (takeB (i:=A) (w:=Indexed.os k) (al (ordinary k j)))
   rw [catO,show k+(m-k)=(m+1-k)+(k-1) by omega,← catO] at e
   exact ordinary (m+1-k) e
 | succ n =>
   have j := RestoreLog.see (i:=A) (w:=[]) f
   simp only [List.nil_append] at j
   rw [show m+2=n+1+((m-n)+1) by omega,catL] at j
   have e := zeros k (takeB (i:=A) (w:=Indexed.os k) (al (ordinary (n+1) j)))
   rw [catO,show k+(m-k)=(m-n)+n by omega,← catO] at e
   exact ordinary (m-n) e
abbrev Code := List Nat
def Good (m : Nat) (w : Code) := ∀ k ∈ w, 0 < k ∧ k ≤ m
def tape (m : Nat) (w : Code) := w.flatMap (record m) ++ [a0]
def script (m : Nat) (w : Code) := w.reverse.map (pulse m)
def asks (m : Nat) : Nat → Wd
 | 0 => [b0]
 | i+1 => tick m ++ asks m i
def scanner (m i : Nat) := op B (asks m i)
variable {w : Code}
theorem loadAll (hw : Good m w) (a : Walk u p q B l (tape m w)) :
 Walk u p q A (script m w ++ l) [] := by
 induction w generalizing l with
 | nil => exact bo a
 | cons k w ih =>
   rw [tape,List.flatMap_cons,List.append_assoc] at a
   rw [script,List.reverse_cons,List.map_append,List.append_assoc]
   exact ih (fun i j => hw i (by simp [j])) (fetch (hw k (by simp)).2 a)
theorem play (hw : Good m w) (a : Walk u p q A (script m w ++ l) r) :
 Walk u p q A l (w.flatMap (block m) ++ r) := by
 induction w generalizing l with
 | nil => exact a
 | cons k w ih =>
   rw [script,List.reverse_cons,List.map_append,List.append_assoc] at a
   rw [List.flatMap_cons,List.append_assoc]
   exact expand (hw k (by simp)).2 (takeA (i:=A) (w:=drum m k) (ih (fun i j => hw i (by simp [j])) a))
theorem march (hw : Good m w) (hn : n ≤ m)
 (a : Walk u p q A (asks m w.length) (Indexed.os n ++ (w.flatMap (block m) ++ r))) :
 Walk u p q A [b0] (Indexed.os (w.foldl step n) ++ r) := by
 induction w generalizing n with
 | nil => exact a
 | cons k w ih =>
   obtain ⟨e,g⟩ := hw k (by simp)
   rw [List.flatMap_cons,List.append_assoc,List.length_cons,asks] at a
   exact ih (fun i j => hw i (by simp [j])) (by unfold step; split <;> omega) (hop e g hn a)
theorem mirrorAsk (m i : Nat) (a : Walk u p q B l (asks m i ++ r)) :
 Walk u p q B l r := by
 induction i with
 | zero => exact bl a
 | succ i ih =>
   rw [asks,tick,List.append_assoc,List.append_assoc,List.cons_append] at a
   have e := takeB (i:=C) (w:=[]) (drain m a)
   exact ih (drain (m+2) (RestoreLog.see (i:=B) (w:=[]) e))
def result (w : Code) := decide (w.foldl step 0 ≠ 0)
theorem reads (hw : Good m w) : Depth136.Reads (scanner m w.length) (tape m w) (result w) := by
 intro p y h
 have d0 : Stored y [] y := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
 have k := execOp (i:=B) (w:=asks m w.length) (show Go (scanner m w.length ⬝ y) (scanner m w.length) y from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) d0 h
 rw [List.append_nil] at k
 have a := al (march (n:=0) (r:=[]) hw (by omega) (play hw (loadAll hw (mirrorAsk m w.length k))))
 unfold result
 cases eq : w.foldl step 0 with
 | zero =>
   rw [eq] at a
   obtain ⟨v,c,l1,r1⟩ := a
   have d1 : Via v (cap p S) := r1
   obtain ⟨z,t1⟩ := bank p S 0 v
   exact ⟨z,((c.thenGo (d1.rd v)).thenGo t1).thenGo (l1.extra _ _)⟩
 | succ n =>
   rw [eq] at a
   obtain ⟨v,c,l1,_⟩ := bo a
   exact ⟨v,c.thenGo (l1.normal v)⟩
#print axioms reads
theorem expandAt (h : k ≤ m) (a : At u p q A (drum m k ++ l) (drum m k ++ r)) :
 At u p q A l (block m k ++ r) := by
 simp only [drum,List.append_assoc,List.cons_append] at a
 have f := zerosL (m-k) (zerosL k (left (i:=A) (w:=Indexed.os k) (zerosL (m-k) a)))
 rw [catO,show k+(m-k) = m by omega] at f
 simpa only [block,List.append_assoc,List.cons_append] using f
theorem ordinaryAt (n : Nat) (a : At u p q A (ls n ++ l) (Indexed.os n ++ r)) :
 At u p q A l r := by
 induction n with
 | zero => exact a
 | succ n ih => exact ih (ra (lb a))
theorem clearAt (h : k ≤ m) (a : At u p q A (ls (cost m) ++ l) (block m k ++ r)) :
 At u p q A l r := by
 rw [cost,Nat.add_assoc,catL,block,List.append_assoc,List.cons_append] at a
 have f := ordinaryAt m a
 rw [Nat.add_comm 1 m] at f
 have e := zerosL k (rightStep (i:=A) (w:=Indexed.os k) (lb f))
 rw [catO,show k+(m-k)=m by omega] at e
 exact ordinaryAt m e

theorem mirror (h : k ≤ m) : Mirror (cost m+1) [pulse m k] := by
 intro u p q l r a
 have f := expandAt h (rightStep (i:=A) (w:=drum m k) a)
 rw [show ls (cost m+1) = ls (cost m) ++ [b0] from List.replicate_succ',List.append_assoc] at f
 exact lb (clearAt h f)
theorem pay (h : k ≤ m) : Wire.Pay (cost m) 0 [pulse m k] := by
 intro u p q l r a
 exact clearAt h (expandAt h (left (i:=A) (w:=drum m k) a))
def Live (m : Nat) (p : Term) (w : Code) (x : Term) := Next x p ∧ Right (cap p S) (tape m w) x
def command (m n : Nat) (f : Bool → Nat) :=
 Feedback.branch (scanner m n) (pen m (f false)) (pen m (f true))
def Valid (m : Nat) (f : Bool → Nat) := ∀ b, 0 < f b ∧ f b ≤ m
variable {f : Bool → Nat}
theorem commit (hf : Valid m f) (hw : Good m w) (h : Live m p w x) :
 ∃ z i, 12 ≤ i ∧ Pre i (command m w.length f ⬝ x) p (t z) ∧
   Live m p (f (result w) :: w) z := by
 obtain ⟨z,k⟩ := reads hw (passR (Feedback.via (pen m (f false)) (pen m (f true)) _) h.2)
 have eq : (if result w then t z else rho p S z) = (if !result w then rho p S z else t z) := by cases result w <;> rfl
 rw [eq] at k
 have sa : Feedback.Safe (pen m (f false)) x := Wire.safe (mirror (hf false).2) (pay (hf false).2) _
 obtain ⟨y,n,g,d,j,e⟩ := Feedback.timedChoice (scanner m w.length) (pen m (f false))
   (pen m (f true)) x p S z (!result w) h.1 k sa
 rw [show (if !result w then pen m (f false) else pen m (f true)) = pen m (f (result w)) by cases result w <;> rfl] at d
 have b := (hf (result w)).2
 obtain ⟨u,c,l1,r1⟩ := Wire.write (mirror b) (pay b)
   (show Go (pen m (f (result w)) ⬝ y) (pen m (f (result w))) y from ⟨0,fun _ => ⟨_,rfl⟩⟩)
   (show Left p [] y from j) (passR e h.2)
 obtain ⟨j1,e1⟩ := c.thenGo (l1 u)
 refine ⟨u,n+j1,by omega,Preserve.timed d e1,l1,?_⟩
 rw [tape,List.flatMap_cons,List.append_assoc]
 exact r1
#print axioms commit
def input (m : Nat) (f : Bool → Nat) (w : Code) :=
 let p := Depth136.monitor (scanner m (w.length+1))
 command m w.length f ⬝ plain p (cells (tape m w) (cap p S))
theorem answer (hf : Valid m f) (hw : Good m w) :
 Depth136.reaches (input m f w) ↔ result (f (result w) :: w) = true := by
 let p := Depth136.monitor (scanner m (w.length+1))
 have h : Live m p w (plain p (cells (tape m w) (cap p S))) :=
    ⟨plainT _ _,passR (plainVia _ _) (by
      have j := pushR (tape m w) (show Right (cap p S) [] (cap p S) from ident _)
      simpa using j)⟩
 have g : Good m (f (result w)::w) := by
   intro i j
   rcases List.mem_cons.mp j with rfl|e
   · exact hf _
   · exact hw _ e
 obtain ⟨z,i,_,d,r⟩ := commit hf hw h
 exact Depth136.exactBit (reads g) d r
theorem skip (a c : Code) (n : Nat) :
 (a++c).foldl step (a.length+n) = c.foldl step n := by
 induction a with
 | nil => simp
 | cons k a ih =>
   rw [List.cons_append,List.foldl_cons, List.length_cons,show step (a.length+1+n) k = a.length+n by
     unfold step; split <;> omega]
   exact ih
theorem jump (a c : Code) :
 ((a.length+1)::(a++c)).foldl step 0 = c.foldl step 0 := by
 simpa [step] using skip a c 0
theorem leave (a : Code) (b : Bool) :
 ((a.length+1+b.toNat)::a).foldl step 0 = b.toNat := by
 rw [List.foldl_cons,show step 0 (a.length+1+b.toNat) = a.length+b.toNat by simp [step]]
 simpa using skip a [] b.toNat
def choice (c : Bool) := if c then 3 else 2
def program (a : Code) (c y z : Bool) :=
 [a.length+3,a.length+3+y.toNat,a.length+2+z.toNat] ++ a ++ [1+c.toNat]
theorem first (a : Code) (c y z : Bool) : result (program a c y z) = c := by
 let l := [a.length+3+y.toNat,a.length+2+z.toNat] ++ a
 have eq : program a c y z = (l.length+1)::(l++[1+c.toNat]) := by
   simp [program,l,Nat.add_comm]; omega
 rw [result,eq,jump]
 cases c <;> rfl
theorem second (a : Code) (c y z : Bool) :
 result (choice c :: program a c y z) = if c then z else y := by
 cases c
 · let s := [a.length+2+z.toNat] ++ a ++ [1+false.toNat]
   have eq : program a false y z = (a.length+3)::(s.length+1+y.toNat)::s := by
     simp [program,s]
   rw [result,eq,List.foldl_cons,List.foldl_cons,show step (step 0 (choice false)) (a.length+3) = 0 by rfl,leave]
   cases y <;> rfl
 · let s := a ++ [1+true.toNat]
   have eq : program a true y z = (a.length+3)::(a.length+3+y.toNat)::(s.length+1+z.toNat)::s := by
     simp [program,s]
   rw [result,eq,List.foldl_cons,List.foldl_cons,List.foldl_cons,
     show step (step (step 0 (choice true)) (a.length+3)) (a.length+3+y.toNat) = 0 by rfl,leave]
   cases z <;> rfl
theorem select (a : Code) (c y z : Bool) (ha : Good (a.length+4) a) :
 Depth136.reaches (input (a.length+4) choice (program a c y z)) ↔ (if c then z else y) = true := by
 have hf : Valid (a.length+4) choice := by intro b; unfold choice; split <;> omega
 have hw : Good (a.length+4) (program a c y z) := by
   intro i h
   simp only [program,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with ((rfl|rfl|rfl)|e)|rfl
   · omega
   · cases y <;> simp <;> omega
   · cases z <;> simp <;> omega
   · exact ha i e
   · cases c <;> simp <;> omega
 rw [answer hf hw,first,second]
#print axioms select
open Rank in
theorem pure (m : Nat) (f : Bool → Nat) (w : Code) : Closed (input m f w) := by
 have cp (k : Nat) : Closed (pulse m k) := by
   have e : Closed (give k) := cleanOp A (clOs _)
   exact cleanOp A (by simp [drum,e])
 have cw (k : Nat) : Closed (wire (cost m+1) [pulse m k]) := cleanOp B (by simp [mid,cp])
 have ce (k : Nat) : Closed (pen m k) := cleanOp A (by simp [Grove.payload,cw])
 have ca (n : Nat) : Clean (asks m n) := by
   induction n <;> simp [asks,tick, *]
 have cs (n : Nat) : Closed (scanner m n) := cleanOp B (ca n)
 have ct : Closed (Reflection.flag 0) := by simp [Reflection.flag,Reflection.A,Reflection.F,Reflection.mark,Closed]
 have cc : Closed (command m w.length f) := by
   simp [command,Feedback.branch,rows,pack,install,Head45.w,Closed,ce,cs,T]
 let p := Depth136.monitor (scanner m (w.length+1))
 have cm : Closed p := by
   simp [p,Depth136.monitor,Depth136.stopTest,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,ct,cs,T]
 have cb : Closed (cap p S) := by simp [cap,d,s,t,Head45.w,Closed,cm]
 have ls1 (l : Code) : Clean (l.flatMap (record m)) := by
   induction l <;> simp [record, *]
 have z (l : Wd) (h : Clean l) : Closed (cells l (cap p S)) := by
   induction l with
   | nil => exact cb
   | cons g l ih =>
     rw [clCons] at h
     simp [cells,cell,delta,t,Closed,h.1,ih h.2]
 have t1 := z (tape m w) (by simp [tape,ls1])
 change Closed (command m w.length f ⬝ plain p (cells (tape m w) (cap p S)))
 simp [plain,t,Closed,cc,cm,t1]
#print axioms pure
-- What would remain if an unbounded replay driver were available?
def observe (w : Code) (i : Nat) := decide (w.foldl step i ≠ 0)
def profile (m : Nat) (w : Code) := (List.range m).map (observe w)
theorem profileEq {a d : Code} :
 profile m a = profile m d ↔ ∀ i, i < m → observe a i = observe d i := by
 simp [profile,List.map_inj_left]
theorem shift (w : Code) (k i : Nat) :
 observe (k::w) (i+1) = observe w i := by simp [observe,step]
theorem front (k : Nat) (w : Code) :
 result (k::w) = observe w (k-1) := by simp [result,observe,step]
theorem update {a d : Code} (e : profile m a = profile m d) (hk : k ≤ m) :
 profile m (k::a) = profile m (k::d) := by
 apply profileEq.mpr
 intro i hi
 cases i with
 | zero => exact (front k a).trans ((profileEq.mp e _ (by omega)).trans (front k d).symm)
 | succ i => rw [shift,shift]; exact profileEq.mp e i (by omega)

def grow (f : Bool → Nat) (w : Code) : Nat → Code
 | 0 => w
 | n+1 => f (result (grow f w n)) :: grow f w n
theorem finiteFeedback {a d : Code} (hf : Valid m f) (e : profile m a = profile m d) (n : Nat) :
 profile m (grow f a n) = profile m (grow f d n) ∧ result (grow f a n) = result (grow f d n) := by
 have b : 0 < m := Nat.lt_of_lt_of_le (hf true).1 (hf true).2
 have j : profile m (grow f a n) = profile m (grow f d n) := by
   induction n with
   | zero => exact e
   | succ n ih =>
     have eq : result (grow f a n) = result (grow f d n) := profileEq.mp ih 0 b
     rw [grow,grow,eq]
     exact update ih (hf _).2
 exact ⟨j,profileEq.mp j 0 b⟩
#print axioms finiteFeedback
