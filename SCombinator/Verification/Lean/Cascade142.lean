import Shadow141
namespace Cascade142
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {u p q x z : Term} {l r : Wd} {a w : Bits} {b : Bool}
def action (b : Bool) := if b then writer 1 true else sender 0 0 1 RestoreLog.dec
def pad (b : Bool) := if b then 1 else 2
def fee (b : Bool) := if b then 2 else 1
def job (b : Bool) := action b :: Indexed.os (pad b)
def doc (b : Bool) := wire (fee b+1) (job b) :: ls (fee b)
def pen (b : Bool) := sender (fee b) (fee b+1) (pad b) (job b)
def tapeY (a : Bits) := a.reverse.flatMap doc
def jobs (a : Bits) := a.flatMap job
theorem outputA (b : Bool) (g : Walk u p q A (action b :: l) r) :
 Walk u p q A l (record b ++ r) := by
 cases b
 · have j := takeA (i:=A) (w:=payload 0 0 1 RestoreLog.dec) g
   have e := takeA (i:=B) (w:=RestoreLog.dec) (zeros 2 j)
   have f := bo (bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) e)))
   exact bo (al (see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) f)))
 · have j := takeA (i:=A) (w:=payload 1 2 0 [give 1]) g
   have e := takeA (i:=B) (w:=mid 2 [give 1]) (zeros 1 j)
   have f := bo (al (ao (takeB (i:=A) (w:=[a0]) (drain 2 e))))
   exact bo (al (ao (takeA (i:=A) (w:=[a0]) (bo (al f)))))
theorem outputB (b : Bool) (g : Walk u p q B l (action b :: r)) :
 Walk u p q A l (record b ++ r) := by
 cases b
 · have j := takeB (i:=A) (w:=payload 0 0 1 RestoreLog.dec) g
   have e := takeA (i:=B) (w:=RestoreLog.dec) (zeros 2 j)
   have f := bo (bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) e)))
   exact bo (al (see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) f)))
 · have j := takeB (i:=A) (w:=payload 1 2 0 [give 1]) g
   have e := takeA (i:=B) (w:=mid 2 [give 1]) (zeros 1 j)
   have f := bo (al (ao (takeB (i:=A) (w:=[a0]) (drain 2 e))))
   exact bo (al (ao (takeA (i:=A) (w:=[a0]) (bo (al f)))))
theorem doA (b : Bool) (g : At u p q A (action b :: l) r) :
 At u p q A l (record b ++ r) := by
 cases b
 · have j := left (i:=A) (w:=payload 0 0 1 RestoreLog.dec) g
   have e := left (i:=B) (w:=RestoreLog.dec) (zerosL 2 j)
   have f := ra (rb (retain (i:=B) (w:=[]) (rightStep (i:=C) (w:=[]) e)))
   exact ra (lb (retain (i:=A) (w:=[]) (left (i:=C) (w:=[]) f)))
 · have j := left (i:=A) (w:=payload 1 2 0 [give 1]) g
   have e := left (i:=B) (w:=mid 2 [give 1]) (zerosL 1 j)
   have f := ra (lb (la (rightStep (i:=A) (w:=[a0]) (drainL 2 e))))
   exact ra (lb (la (left (i:=A) (w:=[a0]) (ra (lb f)))))
theorem doB (b : Bool) (g : At u p q B l (action b :: r)) :
 At u p q A l (record b ++ r) := by
 cases b
 · have j := rightStep (i:=A) (w:=payload 0 0 1 RestoreLog.dec) g
   have e := left (i:=B) (w:=RestoreLog.dec) (zerosL 2 j)
   have f := ra (rb (retain (i:=B) (w:=[]) (rightStep (i:=C) (w:=[]) e)))
   exact ra (lb (retain (i:=A) (w:=[]) (left (i:=C) (w:=[]) f)))
 · have j := rightStep (i:=A) (w:=payload 1 2 0 [give 1]) g
   have e := left (i:=B) (w:=mid 2 [give 1]) (zerosL 1 j)
   have f := ra (lb (la (rightStep (i:=A) (w:=[a0]) (drainL 2 e))))
   exact ra (lb (la (left (i:=A) (w:=[a0]) (ra (lb f)))))

theorem fetch (b : Bool) (g : Walk u p q B l (doc b ++ r)) :
 Walk u p q B (job b ++ l) r := by
 have j := takeB (i:=B) (w:=mid (fee b+1) (job b)) (r:=ls (fee b) ++ r) g
 simp only [mid,List.append_assoc] at j
 have e := one b (al (outputB b (drain (fee b+1) j)))
 cases b
 · have k := bo e
   exact bl (al (bo (al (see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) k)))))
 · exact drain 2 (al (bo (al (ao (takeA (i:=A) (w:=[a0]) (bo e))))))
theorem mirror (b : Bool) : Mirror (fee b+1) (job b) := by
 intro u p q l r g
 cases b
 · have j := lb (doB false g)
   have f := ra (Wire.read Wire.glMirror (d:=0) j)
   exact lb (ra (lb (ca (lg f))))
 · have j := lb (doB true g)
   have f := ra (Wire.read (Wire.giveMirror 1) (d:=1) j)
   exact lb (ra (lb (giveA 1 f)))
theorem pay (b : Bool) : Wire.Pay (fee b) (pad b) (job b) := by
 intro u p q l r g
 cases b
 · have j := lb (zerosL 2 (doA false g))
   have f := ra (Wire.read Wire.glMirror (d:=0) j)
   exact ra (lb (ca (lg f)))
 · have j := lb (zerosL 1 (doA true g))
   have f := ra (Wire.read (Wire.giveMirror 1) (d:=1) j)
   exact ra (lb (giveA 1 f))
theorem fetchY (w : Bits) (g : Walk u p q B l (tapeY w ++ r)) :
 Walk u p q B (jobs w ++ l) r := by
 induction w generalizing r with
 | nil => exact g
 | cons b w ih =>
   rw [tapeY,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc] at g
   rw [jobs,List.flatMap_cons,List.append_assoc]
   exact fetch b (ih g)
theorem transfer (w : Bits) (g : Walk u p q A (jobs w ++ l) (data a)) :
 Walk u p q A l (data (a ++ w)) := by
 induction w generalizing a with
 | nil => simpa [jobs] using g
 | cons b w ih =>
   rw [jobs,List.flatMap_cons,List.append_assoc] at g
   have e := zeros (pad b) (outputA b g)
   rw [show a ++ b::w = (a ++ [b]) ++ w by simp]
   apply ih
   rw [data,RestoreLog.cat,List.append_assoc]
   simpa [jobs,tape,data] using e
def store (a w : Bits) := tapeY w ++ a0 :: data a
def live (p : Term) (a w : Bits) (x : Term) := Right (cap p S) (store a w) x
theorem openY (h : live p a w x) :
 Walk (loan 4 ⬝ x) x (cap p S) A (jobs w ++ ls 4) (data a) := by
 have b : Stored x [] x := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
 have g := execOp (i:=B) (w:=ls 4) (show Go (loan 4 ⬝ x) (loan 4) x from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) b h
 exact bo (fetchY w (r:=a0 :: data a) (drain 4 g))
theorem middle (v : Bits) (h : live p a (w++v) x) :
 Walk (loan 4 ⬝ x) x (cap p S) A (jobs v ++ ls 4) (data (a ++ w)) := by
 have g := openY h
 rw [jobs,List.flatMap_append,List.append_assoc] at g
 exact transfer w g
theorem test (h : live p a w x) :
 ∃ z, Go (loan 4 ⬝ x) x (if bit (a++w) then rho p S z else t z) := by
 have j := al (transfer w (openY h))
 have k := bo (fetchAll (a++w) (r:=[a0,P]) j)
 have e : Walk (loan 4 ⬝ x) x (cap p S) A (ls 3) (stock (RestoreLog.val (a++w))) :=
    replayAll (a++w) 0 k
 unfold bit
 cases eq : RestoreLog.val (a++w) with
 | zero =>
   rw [eq] at e
   have e1 := ao (takeB (i:=A) (w:=[a0]) (al e))
   obtain ⟨y,c,l1,r1⟩ := al (bo (al e1))
   have d1 : Via y (cap (p) S) := r1
   obtain ⟨z,t1⟩ := bank (p) S 0 y
   exact ⟨z,((c.thenGo (d1.rd y)).thenGo t1).thenGo (l1.extra _ _)⟩
 | succ n =>
   rw [eq] at e
   have e2 := al (bo (al e))
   have ok : ∃ r, Walk (loan 4 ⬝ x) x (cap p S) A [] r := by
     cases n with
     | zero => exact ⟨_,bo (al (ao (takeB (i:=A) (w:=[a0]) e2)))⟩
     | succ n =>
       cases n with
       | zero => exact ⟨_,ao (takeB (i:=A) (w:=[a0]) (al (bo e2)))⟩
       | succ n => exact ⟨_,bo (al (bo e2))⟩
   obtain ⟨_,y,c,l1,_⟩ := ok
   exact ⟨y,c.thenGo (l1.normal y)⟩

#print axioms transfer
#print axioms test
def command (f : Bool → Bool) := Feedback.branch (loan 4) (pen (f true)) (pen (f false))
def drive (f : Bool → Bool) := perm (command f)
def session (f : Bool → Bool) (a w : Bits) (x : Term) := Next x (drive f) ∧ live (drive f) a w x
def input (f : Bool → Bool) (a w : Bits) :=
 Routes60.seed (drive f) (cap (drive f) S) [] (store a w)
def extend (f : Bool → Bool) (a w : Bits) := w ++ [f (bit (a++w))]
def word (f : Bool → Bool) (a w : Bits) : Nat → Bits
 | 0 => w
 | j+1 => extend f a (word f a w j)
variable {f : Bool → Bool}
theorem emit (b : Bool) (h : Next x p) (e : live p a w x) :
 ∃ z, Go (pen b ⬝ x) p (t z) ∧ Next z p ∧ live p a (w++[b]) z := by
 obtain ⟨z,g,l,r⟩ := Wire.write (mirror b) (pay b)
    (show Go (pen b ⬝ x) (pen b) x from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left p [] x from h) e
 refine ⟨z,g.thenGo (l z),l,?_⟩
 unfold live store
 rw [tapeY,List.reverse_append,List.flatMap_append,List.append_assoc]
 simpa [doc,store,tapeY] using r
theorem stage (h : session f a w x) :
 ∃ z k, 12 ≤ k ∧ Pre k (command f ⬝ x) (drive f) (t z) ∧ session f a (extend f a w) z := by
 let b := bit (a++w)
 have g := Feedback.via (pen (f true)) (pen (f false)) x
 obtain ⟨v,e⟩ := test (show live (drive f) a w _ from passR g h.2)
 obtain ⟨y,j,l,d,c,v1⟩ := Feedback.timedChoice (loan 4) (pen (f true)) (pen (f false))
    x (drive f) S v b h.1 e (Wire.safe (mirror _) (pay _) _)
 rw [show (if b then pen (f true) else pen (f false)) = pen (f b) by cases b <;> rfl] at d
 obtain ⟨z,⟨k,s⟩,j1,k1⟩ := emit (f b) c (show live (drive f) a w y from passR v1 h.2)
 exact ⟨z,j+k,by omega,Preserve.timed d s,j1,k1⟩
theorem cycle (h : session f a w x) :
 ∃ z k, 15 ≤ k ∧ Pre k (drive f ⬝ t x) (drive f) (t z) ∧ session f a (extend f a w) z := by
 have b : session f a w (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
    passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 obtain ⟨z,k,g,d,r⟩ := stage b
 exact ⟨z,3+k,by omega,Preserve.timed (show Pre 3 (drive f ⬝ t x) (command f) (relay x)
   from fun _ => ⟨_,rfl⟩) d,r⟩
theorem forever (f : Bool → Bool) (a w : Bits) (j : Nat) :
 ∃ z k, 15*j ≤ k ∧ Pre k (input f a w) (drive f) (t z) ∧ session f a (word f a w j) z := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start (drive f) (cap (drive f) S) [] (store a w)
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨x,i,by simp,e,k,r⟩
 | succ j ih =>
   obtain ⟨x,i,h,d,r⟩ := ih
   obtain ⟨z,k,g,c,s⟩ := cycle r
   exact ⟨z,i+k,by omega,Preserve.timed d c,s⟩
#print axioms emit
#print axioms forever
def guard (f : Bool → Bool) (x : Term) :=
 Feedback.guard (pen (f true)) (pen (f false)) (relay x)
theorem entered (f : Bool → Bool) (a w : Bits) (j : Nat) :
 ∃ g k, 15*(j+1) ≤ k ∧ Pre k (input f a w) (loan 4) g ∧
 live (drive f) a (word f a w j) g := by
 obtain ⟨x,k,b,d,c,h⟩ := forever f a w j
 have v : Via (relay x) x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
 exact ⟨guard f x,k+15,by omega,Preserve.timed d (show Pre 15 (drive f ⬝ t x)
   (loan 4) (guard f x) from fun _ => ⟨_,rfl⟩),passR ((Feedback.via _ _ _).chain v) h⟩
def active (p q : Term) (a w : Bits) (x : Term) :=
 Stored p (jobs w ++ ls 4) x ∧ Right q (data a) x
theorem snapshot (f : Bool → Bool) (a w : Bits) (j : Nat) (v r : Bits)
 (h : word f a w j = v ++ r) :
 ∃ g x k, 15*(j+1) ≤ k ∧ Pre k (input f a w) x (t x) ∧
   active g (cap (drive f) S) (a++v) r x := by
 obtain ⟨g,i,d,c,l⟩ := entered f a w j
 rw [h] at l
 obtain ⟨x,⟨k,e⟩,u,t1⟩ := middle r l
 exact ⟨g,x,i+k,by omega,Preserve.timed c e,u,t1⟩
theorem amount (a : Bits) (n : Nat) :
 RestoreLog.val (a ++ List.replicate n true) = RestoreLog.val a + n := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [List.replicate_succ',← List.append_assoc]
   rw [show ∀ l, RestoreLog.val (l ++ [true]) = RestoreLog.val l + 1 from
     fun _ => by simp [RestoreLog.val,List.foldl_append,change],ih]
   omega
def plus : Bool → Bool := fun _ => true
theorem generate (j : Nat) : word plus [] [] j = List.replicate j true := by
 induction j with
 | zero => rfl
 | succ j ih => rw [word,extend,ih,List.replicate_succ']; rfl
theorem allPairs (m n : Nat) :
 ∃ g x k, 15*(m+n+1) ≤ k ∧ Pre k (input plus [] []) x (t x) ∧
   active g (cap (drive plus) S) (List.replicate m true) (List.replicate n true) x := by
 exact snapshot plus [] [] (m+n) (List.replicate m true) (List.replicate n true)
   (by rw [generate]; induction n with | zero => simp | succ n ih => rw [Nat.add_succ,List.replicate_succ',ih,List.replicate_succ' (n:=n),List.append_assoc])
theorem collapse (f : Bool → Bool) (a w : Bits) :
 RestoreLog.val (a ++ extend f a w) =
 change (RestoreLog.val (a++w)) (f (decide (RestoreLog.val (a++w) = 0))) := by
 simp [extend,bit,RestoreLog.val,List.foldl_append]
#print axioms snapshot
#print axioms allPairs
#print axioms collapse
open Rank in
theorem pure (f : Bool → Bool) (a w : Bits) : Closed (input f a w) := by
 have hp : Closed P := cleanOp A (clOs _)
 have hg : Closed g0 := cleanOp C (by simp)
 have hc : Closed (cmdW 1 true) := hp
 have w1 : Closed (wire (cost 1 true) [cmdW 1 true]) := cleanOp B (by simp [mid,hc])
 have w0 : Closed (wire 0 RestoreLog.dec) := cleanOp B (by simp [mid,RestoreLog.dec,hg])
 have ca (b : Bool) : Closed (action b) := by
   cases b
   · exact cleanOp A (by simp [Grove.payload,w0])
   · exact cleanOp A (by simp [Grove.payload,w1])
 have cw (b : Bool) : Closed (wire (fee b+1) (job b)) := cleanOp B (by simp [mid,job,ca])
 have cp (b : Bool) : Closed (pen b) := cleanOp A (by simp [Grove.payload,cw])
 have cl : Closed (loan 4) := cleanOp B (clLs _)
 have cd : Closed (drive f) := by
   simp [drive,command,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,cp,cl,T]
 have cb : Closed (cap (drive f) S) := by simp [cap,d,s,t,Head45.w,Closed,cd]
 have rec1 (b : Bool) : Clean (record b) := by cases b <;> simp [record,entry,w0,w1]
 have ls1 (l : Bits) : Clean (l.flatMap record) := by induction l <;> simp [*]
 have ls2 (l : Bits) : Clean (l.flatMap doc) := by induction l <;> simp [doc, *]
 have z (l : Wd) (h : Clean l) : Closed (cells l (cap (drive f) S)) := by
   induction l with
   | nil => exact cb
   | cons g l ih =>
     rw [clCons] at h
     simp [cells,cell,delta,t,Closed,h.1,ih h.2]
 have k := z (store a w) (by simp [store,RestoreLog.data,tape,tapeY,ls1,ls2,hp])
 change Closed (o ⬝ plain (drive f) (cells (store a w) (cap (drive f) S)))
 simp [o,plain,t,Closed,f0,cd,k]
#print axioms pure
theorem writeNow (b : Bool) (g : Go u (action b) x) (h : Stored p l x) (v : Right q r x) :
 Walk u p q A l (record b ++ r) := by
 cases b
 · have j := execOp (i:=A) (w:=payload 0 0 1 RestoreLog.dec) g h v
   have e := takeA (i:=B) (w:=RestoreLog.dec) (zeros 2 j)
   have f := bo (bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) e)))
   exact bo (al (see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) f)))
 · have j := execOp (i:=A) (w:=payload 1 2 0 [give 1]) g h v
   have e := takeA (i:=B) (w:=mid 2 [give 1]) (zeros 1 j)
   have f := bo (al (ao (takeB (i:=A) (w:=[a0]) (drain 2 e))))
   exact bo (al (ao (takeA (i:=A) (w:=[a0]) (bo (al f)))))

theorem advance (e : active p q a (b::w) x) :
 ∃ y k, 3 ≤ k ∧ Pre k (x ⬝ t x) y (t y) ∧ active p q (a++[b]) w y := by
 obtain ⟨⟨z,j,c⟩,r⟩ := e
 obtain ⟨i,d⟩ := j.normal x
 let v := view z (t x)
 have g : Pre 3 (cell (action b) z ⬝ t x) (action b) v := fun _ => ⟨_,rfl⟩
 have f : Stored p (Indexed.os (pad b) ++ (jobs w ++ ls 4)) v := by
   change Stored p ((Indexed.os (pad b) ++ jobs w) ++ ls 4) z at c
   rw [List.append_assoc] at c
   exact passStored ⟨fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩ c
 obtain ⟨y,⟨m,h⟩,s,t1⟩ := zeros (pad b) (writeNow b
   (show Go (action b ⬝ v) (action b) v from ⟨0,fun _ => ⟨_,rfl⟩⟩) f (passR (viewVia _ _) r))
 refine ⟨y,i+(3+m),by omega,Preserve.timed d (Preserve.timed g h),s,?_⟩
 rw [data,RestoreLog.cat,List.append_assoc]
 simpa [tape,data] using t1
theorem regression :
 ∃ g x y z i j k, Pre i (input plus [] []) x (t x) ∧
   active g (cap (drive plus) S) [true] [true,true] x ∧
   3 ≤ j ∧ Pre j (x ⬝ t x) y (t y) ∧ active g (cap (drive plus) S) [true,true] [true] y ∧
   3 ≤ k ∧ Pre k (y ⬝ t y) z (t z) ∧ active g (cap (drive plus) S) [true,true,true] [] z := by
 obtain ⟨g,x,i,_,d,h⟩ := allPairs 1 2
 obtain ⟨y,j,b,f,r⟩ := advance (w:=[true]) (b:=true) h
 obtain ⟨z,k,c,e,u⟩ := advance r
 exact ⟨g,x,y,z,i,j,k,d,h,b,f,r,c,e,u⟩
#print axioms advance
#print axioms regression
def balance (f : Bool → Bool) (a w : Bits) (j : Nat) :=
 RestoreLog.val (a ++ word f a w j)
theorem congruence (f : Bool → Bool) (a w a' w' : Bits)
 (h : RestoreLog.val (a++w) = RestoreLog.val (a'++w')) (j : Nat) :
 balance f a w j = balance f a' w' j := by
 induction j with
 | zero => exact h
 | succ j ih =>
   unfold balance at ih ⊢
   rw [word,word,collapse,collapse,ih]
theorem sameChoices (f : Bool → Bool) (a w a' w' : Bits)
 (h : RestoreLog.val (a++w) = RestoreLog.val (a'++w')) (j : Nat) :
 f (bit (a ++ word f a w j)) = f (bit (a' ++ word f a' w' j)) := by
 change f (decide (balance f a w j = 0)) = f (decide (balance f a' w' j = 0))
 rw [congruence f a w a' w' h j]
theorem mixed (f : Bool → Bool) (j : Nat) :
 f (bit ([] ++ word f [] [true,false,true] j)) =
 f (bit ([] ++ word f [] [false,true] j)) := sameChoices _ _ _ _ _ (by rfl) _
#print axioms sameChoices
end Cascade142
namespace Cascade142
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
def pair (g x : Term) (m n : Nat) :=
 active g (cap (drive plus) S) (List.replicate m true) (List.replicate n true) x
theorem onward {g x : Term} (i m n : Nat) (h : pair g x m (i+n)) :
 ∃ y k, 3*i ≤ k ∧ Pre k (x ⬝ t x) y (t y) ∧ pair g y (m+i) n := by
 induction i generalizing x m with
 | zero => rw [Nat.zero_add] at h; exact ⟨x,0,by simp,fun _ => ⟨_,rfl⟩,h⟩
 | succ i ih =>
   rw [Nat.succ_add] at h
   obtain ⟨z,j,c,e,d⟩ := advance (w:=List.replicate (i+n) true) (b:=true) h
   have r : pair g z (m+1) (i+n) := by
     unfold pair
     rw [List.replicate_succ']
     exact d
   obtain ⟨y,k,b,f,s⟩ := ih (m+1) r
   rw [show m+i.succ = m+1+i by omega]
   exact ⟨y,j+k,by omega,Preserve.timed e f,s⟩
theorem oddResidual (m n : Nat) :
 ∃ g x y i j, Pre i (input plus [] []) x (t x) ∧ pair g x m (2*n+3) ∧
  6 ≤ j ∧ Pre j (x ⬝ t x) y (t y) ∧ pair g y (m+2) (2*n+1) := by
 obtain ⟨g,x,i,_,e,h⟩ := allPairs m (2*n+3)
 obtain ⟨y,j,c,f,d⟩ := onward (g:=g) (x:=x) 2 m (2*n+1)
   (by rw [show 2+(2*n+1) = 2*n+3 by omega]; exact h)
 exact ⟨g,x,y,i,j,e,h,c,f,d⟩
#print axioms oddResidual
end Cascade142
