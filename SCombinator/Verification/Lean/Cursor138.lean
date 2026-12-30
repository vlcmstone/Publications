import Hop137
namespace Cursor138
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x : Term} {l r : Wd} {n i : Nat} {w : Bits} {b : Bool}

def G := [g0,b0]
def stride := G ++ G ++ [b0,b0]
def probe := G ++ [b0] ++ G ++ [b0]
def block (b : Bool) : Wd := if b then [a0,a0,RestoreLog.P] else Indexed.os 4
def tail (w : Bits) := w.flatMap block ++ [give 4]
def extra := Depth136.extra
def steps : Nat → Wd
 | 0 => []
 | n+1 => stride ++ steps n
def bit : Bits → Bool
 | [] => false
 | b::_ => b

theorem gl (a : Walk u p q A (g0::b0::l) (a0::r)) : Walk u p q A l r :=
 bo (al (RestoreLog.see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) a)))
theorem endG (a : Walk u p q A (g0::b0::l) (give 4::r)) :
 Walk u p q A l (Indexed.os 3 ++ give 4::r) :=
 bo (al (zeros 4 (RestoreLog.see (i:=A) (w:=Indexed.os 4) (takeA (i:=C) (w:=[]) a))))
theorem advance (w : Bits) (b : Bool) (a : Walk u p q A (stride ++ l) (extra b ++ tail w)) :
 Walk u p q A l (extra b ++ tail (w.drop 1)) := by
 cases w with
 | nil =>
   cases b
   · exact bo (al (bo (al (gl (endG a)))))
   · exact bo (al (bo (al (endG (gl a)))))
 | cons c w =>
   simp only [tail,List.flatMap_cons,List.append_assoc,List.drop_one,List.tail_cons] at a ⊢
   cases b <;> cases c
   · exact bo (al (bo (al (gl (gl a)))))
   · exact bo (al (ao (takeB (i:=A) (w:=[a0]) (al (gl (gl a))))))
   · exact bo (al (bo (al (gl (gl a)))))
   · exact ao (takeB (i:=A) (w:=[a0]) (al (bo (al (gl (gl a))))))
theorem sample (w : Bits) (a : Walk u p q A (probe ++ l) (tail w)) :
 Walk u p q A l (extra (bit w) ++ tail (w.drop 1)) := by
 cases w with
 | nil => exact bo (al (gl (bo (al (endG a)))))
 | cons c w =>
   simp only [tail,List.flatMap_cons,List.append_assoc,List.drop_one,List.tail_cons] at a ⊢
   cases c
   · exact bo (al (gl (bo (al (gl a)))))
   · have k := takeA (i:=C) (w:=[]) (bo (al (gl a)))
     exact ao (takeB (i:=A) (w:=[a0]) (al (bo (al (ao (RestoreLog.see (i:=A) (w:=[a0]) k))))))
theorem move (n : Nat) (w : Bits) (b : Bool)
 (a : Walk u p q A (steps n ++ l) (extra b ++ tail w)) :
 Walk u p q A l (extra b ++ tail (w.drop n)) := by
 induction n generalizing w with
 | zero => exact a
 | succ n ih =>
   rw [steps,List.append_assoc] at a
   simpa only [List.drop_drop,Nat.add_comm 1 n] using ih (w.drop 1) (advance w b a)

theorem clean (n : Nat) (a : Walk u p q B l (steps n ++ r)) : Walk u p q B l r := by
 induction n with
 | zero => exact a
 | succ n ih =>
   have k := bl (RestoreLog.see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) a))
   exact ih (bl (bl (bl (RestoreLog.see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) k)))))
def query (n : Nat) := probe ++ (steps n ++ ls 6)
def scan (n : Nat) := op B (query n)
def mem (w : Bits) := a0 :: tail w
variable {hist : Wd}
def Log (p : Term) (w : Bits) (i : Nat) (hist : Wd) (x : Term) :=
 Right (cap p S) hist x ∧
   ∀ {u q l}, Walk u q (cap p S) B l hist → Walk u q (cap p S) A (steps i ++ l) (tail w)
def Live (p : Term) (w : Bits) (i : Nat) (hist : Wd) (x : Term) := Next x p ∧ Log p w i hist x
theorem test (h : Log p w i hist x) (le : w.length ≤ n) :
 ∃ z, Go (scan n ⬝ x) x (if bit (w.drop i) then t z else rho p S z) := by
 obtain ⟨k,f⟩ := h
 have d0 : Stored x [] x := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
 have a := execOp (i:=B) (w:=query n) (show Go (scan n ⬝ x) (scan n) x from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) d0 k
 rw [List.append_nil,query,List.append_assoc,List.append_assoc] at a
 have j := bl (bl (RestoreLog.see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) a)))
 have e := bl (bl (RestoreLog.see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) j)))
 have b0' := f (drain 6 (clean n e))
 have b1 := sample (w.drop i) (move i w false b0')
 have b2 := move n _ _ b1
 rw [List.drop_eq_nil_of_le (by simp; omega : ((w.drop i).drop 1).length ≤ n)] at b2
 cases eq : bit (w.drop i) with
 | false =>
   rw [eq] at b2
   obtain ⟨y,c,l1,r1⟩ := al (Hop137.ordinary 4 (zeros 4 (takeB (i:=A) (w:=Indexed.os 4) (al b2))))
   have d1 : Via y (cap p S) := r1
   obtain ⟨z,t1⟩ := bank p S 0 y
   exact ⟨z,((c.thenGo (d1.rd y)).thenGo t1).thenGo (l1.extra _ _)⟩
 | true =>
   rw [eq] at b2
   obtain ⟨y,c,l1,_⟩ := Hop137.ordinary 4 (zeros 4 (takeB (i:=A) (w:=Indexed.os 4) (al (bo (al b2)))))
   exact ⟨y,c.thenGo (l1.normal y)⟩
theorem mirror (n : Nat) : Mirror 0 (steps n) := by
 intro u p q l r a
 induction n with
 | zero => exact a
 | succ n ih =>
   have j := rb (cb (rg a))
   exact ih (rb (rb (rb (cb (rg j)))))
theorem pay (n : Nat) : Wire.Pay 0 (4*n) (steps n) := by
 intro u p q l r a
 induction n with
 | zero => exact a
 | succ n ih =>
   rw [Nat.mul_succ,Nat.add_comm (4*n) 4,← Hop137.catO] at a
   have j := ra (lb (ca (lg a)))
   exact ih (ra (lb (ra (lb (ra (lb (ca (lg j))))))))
def pen (i : Nat) := sender 0 0 (4*i) (steps i)
def cmd (n : Nat) (f : Bool → Nat) := Feedback.branch (scan n) (pen (f false)) (pen (f true))
def next (f : Bool → Nat) (w : Bits) (i : Nat) := i + f (bit (w.drop i))
theorem logVia (h : Log p w i hist x) {y : Term} (v : Via y x) : Log p w i hist y := by
 obtain ⟨k,j⟩ := h
 exact ⟨passR v k,j⟩
theorem cat (i j : Nat) (l : Wd) : steps (i+j) ++ l = steps i ++ (steps j ++ l) := by
 induction i with
 | zero => simp [steps]
 | succ i ih => rw [Nat.succ_add,steps,List.append_assoc,ih,steps,List.append_assoc]
theorem emit (j : Nat) (a : Go u (pen j) x) (h : Live p w i hist x) :
 ∃ z, Go u p (t z) ∧ Live p w (i+j) (wire 0 (steps j)::hist) z := by
 obtain ⟨l1,k,s⟩ := h
 obtain ⟨z,g,b,d⟩ := Wire.write (mirror j) (pay j) a (show Left p [] x from l1) k
 refine ⟨z,g.thenGo (b z),b,d,?_⟩
 intro v q l h
 rw [cat]
 exact s (clean j (takeB (i:=B) (w:=steps j) h))
theorem commit (f : Bool → Nat) (h : Live p w i hist x) (le : w.length ≤ n) :
 ∃ z k, 12 ≤ k ∧ Pre k (cmd n f ⬝ x) p (t z) ∧ Live p w (next f w i) (wire 0 (steps (f (bit (w.drop i))))::hist) z := by
 obtain ⟨z,k⟩ := test (logVia h.2 (Feedback.via (pen (f false)) (pen (f true)) _)) le
 let b := bit (w.drop i)
 rw [show (if bit (w.drop i) then t z else rho p S z) = (if !b then rho p S z else t z) by
   change (if b then t z else rho p S z) = _; cases b <;> rfl] at k
 have sa : Feedback.Safe (pen (f false)) x := Wire.safe (mirror _) (pay _) _
 obtain ⟨y,j,g,d,l1,v⟩ := Feedback.timedChoice (scan n) (pen (f false))
   (pen (f true)) x p S z (!b) h.1 k sa
 rw [show (if !b then pen (f false) else pen (f true)) = pen (f b) by cases b <;> rfl] at d
 obtain ⟨a,⟨m,e⟩,s⟩ := emit (f b) (show Go (pen (f b) ⬝ y) (pen (f b)) y from ⟨0,fun _ => ⟨_,rfl⟩⟩)
   (show Live p w i hist y from ⟨l1,logVia h.2 v⟩)
 exact ⟨a,j+m,by omega,Preserve.timed d e,s⟩
#print axioms commit
def drive (n : Nat) (f : Bool → Nat) := perm (cmd n f)
def input (n : Nat) (f : Bool → Nat) (w : Bits) :=
 Routes60.seed (drive n f) (cap (drive n f) S) [] (mem w)
def addr (f : Bool → Nat) (w : Bits) : Nat → Nat
 | 0 => 0
 | j+1 => next f w (addr f w j)
def trail (f : Bool → Nat) (w : Bits) : Nat → Wd
 | 0 => mem w
 | j+1 => wire 0 (steps (f (bit (w.drop (addr f w j))))) :: trail f w j
variable {f : Bool → Nat}
theorem cycle (h : Live (drive n f) w i hist x) (le : w.length ≤ n) :
 ∃ z k, 15 ≤ k ∧ Pre k (drive n f ⬝ t x) (drive n f) (t z) ∧ Live (drive n f) w (next f w i) (wire 0 (steps (f (bit (w.drop i))))::hist) z := by
 have b : Live (drive n f) w i hist (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
    logVia h.2 ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩⟩
 obtain ⟨z,k,g,d,r⟩ := commit f b le
 exact ⟨z,3+k,by omega,Preserve.timed (show Pre 3 (drive n f ⬝ t x) (cmd n f) (relay x)
   from fun _ => ⟨_,rfl⟩) d,r⟩
theorem forever (f : Bool → Nat) (le : w.length ≤ n) (j : Nat) :
 ∃ z k, 15*j ≤ k ∧ Pre k (input n f w) (drive n f) (t z) ∧
   Live (drive n f) w (addr f w j) (trail f w j) z := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start (drive n f) (cap (drive n f) S) [] (mem w)
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨x,i,by simp,e,k,r,fun a => bo a⟩
 | succ j ih =>
   obtain ⟨x,i,h,d,r⟩ := ih
   obtain ⟨z,k,g,c,s⟩ := cycle r le
   exact ⟨z,i+k,by omega,Preserve.timed d c,s⟩
def policy (b : Bool) := if b then 2 else 1
theorem beyond (w : Bits) (j : Nat) : j ≤ addr policy w j := by
 induction j with
 | zero => simp
 | succ j ih => rw [addr,next,policy]; split <;> omega
#print axioms forever
#print axioms beyond
def encode : Bits → Bits
 | [] => []
 | false::a => false::encode a
 | true::a => true::false::encode a
def reply (w : Bits) (i : Nat) := bit (w.drop (addr policy w i))
theorem bounded (a : Bits) : (encode a).length ≤ 2*a.length := by
 induction a with
 | nil => simp [encode]
 | cons b a ih => cases b <;> simp [encode] <;> omega
theorem follow (b : Bool) (a : Bits) (j : Nat) :
 addr policy (encode (b::a)) (j+1) = policy b + addr policy (encode a) j := by
 induction j with
 | zero => cases b <;> rfl
 | succ j ih =>
   rw [addr,ih,addr,next,next,Nat.add_assoc,← List.drop_drop]
   have h : (encode (b::a)).drop (policy b) = encode a := by cases b <;> rfl
   rw [h]
theorem recovery (a : Bits) (j : Nat) :
 reply (encode a) j = bit (a.drop j) := by
 induction a generalizing j with
 | nil => simp [reply,encode]
 | cons b a ih =>
   cases j with
   | zero => cases b <;> rfl
   | succ j =>
     rw [reply,follow,← List.drop_drop]
     have h : (encode (b::a)).drop (policy b) = encode a := by cases b <;> rfl
     rw [h,List.drop_succ_cons]
     exact ih j
theorem exactWrites (a : Bits) (j : Nat) :
 ∃ z k, 15*j ≤ k ∧ Pre k (input (2*a.length) policy (encode a)) (drive (2*a.length) policy) (t z) ∧
   Live (drive (2*a.length) policy) (encode a) (addr policy (encode a) j) (trail policy (encode a) j) z ∧
   ∃ y d, 15 ≤ d ∧ Pre d (drive (2*a.length) policy ⬝ t z) (drive (2*a.length) policy) (t y) ∧
   Live (drive (2*a.length) policy) (encode a) (addr policy (encode a) j + policy (bit (a.drop j))) (trail policy (encode a) (j+1)) y := by
 obtain ⟨z,k,h,e,r⟩ := forever policy (bounded a) j
 refine ⟨z,k,h,e,r,?_⟩
 rw [← recovery]
 exact cycle r (bounded a)
#print axioms exactWrites
open Rank in
theorem pure (n : Nat) (f : Bool → Nat) (w : Bits) : Closed (input n f w) := by
 have cg : Closed RestoreLog.P := cleanOp A (clOs _)
 have ce : Closed (give 4) := cleanOp A (clOs _)
 have cs (i : Nat) : Clean (steps i) := by
   induction i <;> simp [steps,stride,G, *]
 have cw (i : Nat) : Closed (wire 0 (steps i)) := cleanOp B (by simp [mid,cs])
 have cp (i : Nat) : Closed (pen i) := cleanOp A (by simp [Grove.payload,cw])
 have cq : Closed (scan n) := cleanOp B (by simp [query,probe,G,cs])
 have cm : Closed (drive n f) := by
   simp [drive,Cursor138.cmd,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,cp,cq,T]
 have cb : Closed (cap (drive n f) S) := by simp [cap,d,s,t,Head45.w,Closed,cm]
 have c (b : Bool) : Clean (block b) := by cases b <;> simp [block,cg]
 have ls1 (l : Bits) : Clean (l.flatMap block) := by induction l <;> simp [*]
 have z (l : Wd) (h : Clean l) : Closed (cells l (cap (drive n f) S)) := by
   induction l with
   | nil => exact cb
   | cons g l ih =>
     rw [clCons] at h
     simp [cells,cell,delta,t,Closed,h.1,ih h.2]
 have t1 := z (mem w) (by simp [mem,tail,ls1,ce])
 simp [input,Routes60.seed,plain,t,o,f0,Closed,cells,cm,t1]
#print axioms pure

theorem distinct (a d : Bits) (h : a.length = d.length)
 (e : ∀ j, j < a.length → reply (encode a) j = reply (encode d) j) : a = d := by
 apply List.ext_getElem h
 intro j ha hd
 have k := e j ha
 rw [recovery,recovery,← List.getElem_cons_drop ha,← List.getElem_cons_drop hd] at k
 exact k
variable {α : Type}
theorem memoryBound (n : Nat) (key : Bits → α) (pool : List α)
 (full : ∀ w ∈ Depth136.words n, key (encode w) ∈ pool)
 (ok : ∀ a d, key a = key d → ∀ j, j < n → reply a j = reply d j) :
 2^n ≤ pool.length := by
 let tag := fun a => key (encode a)
 have nd : ((Depth136.words n).map tag).Nodup := by
   rw [List.Nodup,List.pairwise_map]
   apply (Depth136.allDistinct n).imp_of_mem
   intro a d ha hd ne eq
   have e := Depth136.width n a ha
   exact ne (distinct a d (e.trans (Depth136.width n d hd).symm) (by rw [e]; exact ok _ _ eq))
 have sub : (Depth136.words n).map tag ⊆ pool := by
   intro a ha
   obtain ⟨w,e,rfl⟩ := List.mem_map.mp ha
   exact full w e
 simpa [Depth136.size] using nd.length_le_of_subset sub
#print axioms memoryBound

theorem historySize (f : Bool → Nat) (w : Bits) (j : Nat) :
 (trail f w j).length = (mem w).length + j := by
 induction j with
 | zero => rfl
 | succ j ih => rw [trail,List.length_cons,ih,Nat.add_assoc]

theorem retired (w : Bits) (j : Nat) (h : w.length ≤ j) :
 reply w j = false ∧ addr policy w (j+1) = addr policy w j + 1 := by
 have d := List.drop_eq_nil_of_le (Nat.le_trans h (beyond w j))
 simp [reply,addr,next,d,bit,policy]

theorem constantAfter (f : Bool → Nat) (w : Bits) :
 ∀ j, w.length ≤ j → bit (w.drop (addr f w j)) = bit (w.drop (addr f w w.length)) := by
 have dich (t : Nat) : t ≤ addr f w t ∨ ∀ j, t ≤ j → addr f w j = addr f w t := by
   induction t with
   | zero => exact Or.inl (by omega)
   | succ t ih =>
     rcases ih with a|a
     · by_cases e : f (bit (w.drop (addr f w t))) = 0
       · have s (j : Nat) (h : t ≤ j) : addr f w j = addr f w t := by
           induction h with
           | refl => rfl
           | step _ ih => rw [addr,ih,next,e,Nat.add_zero]
         exact Or.inr fun j h => (s j (by omega)).trans (s (t+1) (by omega)).symm
       · left; rw [addr,next]; omega
     · exact Or.inr fun j h => (a j (by omega)).trans (a (t+1) (by omega)).symm
 intro j h
 rcases dich w.length with a|a
 · have g : addr f w w.length ≤ addr f w j := by
     induction h with
     | refl => exact Nat.le_refl _
     | step _ ih => rw [addr,next]; omega
   rw [List.drop_eq_nil_of_le (Nat.le_trans a g),List.drop_eq_nil_of_le a]
 · rw [a j h]
#print axioms constantAfter
#print axioms historySize
#print axioms retired
end Cursor138
