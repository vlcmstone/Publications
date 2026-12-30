import Cascade142
namespace Inject143
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {u p q x z : Term} {l r w : Wd} {a : Bits} {m n : Nat}
def pays (m : Nat) (w : Wd) := ∀ {u p q l r},
 Walk u p q B (ls m ++ l) (w ++ r) → Walk u p q B l r
theorem payCat (f : pays m w) (g : pays n r) : pays (m+n) (w++r) := by
 intro u p q l s h
 rw [ls,addLs,List.append_assoc,List.append_assoc] at h
 exact g (f h)
theorem payGive (n : Nat) : pays (n+1) [give n] := by
 intro u p q l r h
 exact pairW n (al (zeros n (takeB (i:=A) (w:=Indexed.os n) h)))
theorem payDec : pays 0 RestoreLog.dec := by
 intro u p q l r h
 exact bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) h))
theorem payJobs (a : Bits) : ∃ k, pays k (runWord a) := by
 induction a with
 | nil => exact ⟨0,fun h => h⟩
 | cons b a ih =>
   obtain ⟨k,g⟩ := ih
   rw [runWord,List.flatMap_cons]
   cases b
   · exact ⟨_,payCat payDec g⟩
   · exact ⟨_,payCat (payGive 1) g⟩
def body (m : Nat) (w : Wd) := ls (m+1) ++ w ++ [a0]
def gate (m : Nat) (w : Wd) := op A (body m w)
theorem clear (f : pays m w) (h : Walk u p q A (body m w ++ l) (body m w ++ r)) :
 Walk u p q A (w ++ a0 :: l) r := by
 simp only [body,List.append_assoc,List.singleton_append] at h
 exact bo (f (drain (m+1) (al h)))
theorem inject (f : pays m w) (h : Walk u p q A (g0::l) (gate m w::r)) :
 Walk u p q A (w ++ a0 :: l) (gate m w::r) :=
 clear f (see (i:=A) (w:=body m w) (takeA (i:=C) (w:=[]) h))
theorem skip (h : Walk u p q A (g0::l) (a0::r)) :
 Walk u p q A l (a0::r) := see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) h)
def sentinel := gate 4 [give 3]
def stock3 (n : Nat) := Indexed.os n ++ [sentinel]
def delta3 (n : Nat) (b : Bool) := if b then n+1 else if n = 0 then 2 else n-1
def value (a : Bits) := a.foldl delta3 0
theorem pop (h : Walk u p q B l (sentinel::r)) :
 Walk u p q A l (Indexed.os 3 ++ r) :=
 ao (zeros 3 (takeA (i:=A) (w:=Indexed.os 3)
   (clear (payGive 3) (takeB (i:=A) (w:=body 4 [give 3]) h))))
theorem process (b : Bool) (n : Nat) (h : Walk u p q A (script b ++ l) (stock3 n)) :
 Walk u p q A l (stock3 (delta3 n b)) := by
 cases b
 · cases n
   · have k := inject (payGive 3) h
     exact bo (al (ao (zeros 3 (takeA (i:=A) (w:=Indexed.os 3) k))))
   · exact bo (al (skip h))
 · exact ao (takeA (i:=A) (w:=[a0]) h)
theorem play (a : Bits) (n : Nat) (h : Walk u p q A (runWord a ++ l) (stock3 n)) :
 Walk u p q A l (stock3 (a.foldl delta3 n)) := by
 induction a generalizing n with
 | nil => exact h
 | cons b a ih =>
   rw [runWord,List.flatMap_cons,List.append_assoc] at h
   exact ih _ (process b n h)
#print axioms inject
#print axioms play
def report (a : Bits) := decide (value a = 0)
def DD := RestoreLog.dec ++ RestoreLog.dec
def entry2 := wire 0 DD
def down2 := sender 0 0 2 DD
def load : Bits → Wd := fun a => tape a ++ [a0,sentinel]
def Enc (a : Bits) (r : Wd) := ∀ {u p q l}, Walk u p q B l r →
 Walk u p q A (runWord a ++ l) (stock3 0)
theorem init (a : Bits) : Enc a (load a) := by
 intro u p q l h
 exact bo (fetchAll a (r:=[a0,sentinel]) h)
def edits (b : Bool) : Bits := if b then [false,false] else [false]
def payloadD (b : Bool) := if b then DD else RestoreLog.dec
def ink (b : Bool) := sender 0 0 (if b then 2 else 1) (payloadD b)
def prepend (b : Bool) (r : Wd) := wire 0 (payloadD b) :: r
theorem append (b : Bool) (h : Enc a r) : Enc (a ++ edits b) (prepend b r) := by
 intro u p q l g
 have j := takeB (i:=B) (w:=payloadD b) g
 have k : Walk u p q B (payloadD b ++ l) r := by
   cases b
   · exact bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) j))
   · have f := bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) j))
     exact bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) f))
 rw [runWord,List.flatMap_append,List.append_assoc]
 cases b <;> exact h k
theorem mirror (b : Bool) : Mirror 0 (payloadD b) := by
 cases b
 · exact Wire.glMirror
 · exact mirrorCat Wire.glMirror Wire.glMirror
theorem pay (b : Bool) : Wire.Pay 0 (if b then 2 else 1) (payloadD b) := by
 cases b
 · exact Wire.glPay
 · intro u p q l r g
   exact ra (lb (ca (lg (ra (lb (ca (lg g)))))))
def Live (p : Term) (a : Bits) (x : Term) :=
 ∃ r, Enc a r ∧ Right (cap p S) r x
theorem via (h : Live p a x) (g : Via z x) : Live p a z := by
 obtain ⟨r,k,e⟩ := h
 exact ⟨r,k,passR g e⟩
theorem read (h : Live p a x) :
 Walk (loan 5 ⬝ x) x (cap p S) A (runWord a ++ ls 5) (stock3 0) := by
 obtain ⟨r,j,k⟩ := h
 have v : Stored x [] x := ⟨fun _ => ⟨0,fun l => ⟨l,rfl⟩⟩,fun _ _ => ⟨0,fun l => ⟨l,rfl⟩⟩⟩
 exact j (drain 5 (execOp (i:=B) (w:=ls 5) (show Go (loan 5 ⬝ x) (loan 5) x from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) v k))
theorem test (h : Live p a x) :
 ∃ z, Go (loan 5 ⬝ x) x (if report a then rho p S z else t z) := by
 have b : Walk (loan 5 ⬝ x) x (cap p S) A (ls 5) (stock3 (value a)) := play a 0 (read h)
 unfold report
 cases eq : value a with
 | zero =>
   rw [eq] at b
   obtain ⟨y,c,l1,r1⟩ := al (Hop137.ordinary 3 (pop (al b)))
   have v : Via y (cap p S) := r1
   obtain ⟨z,k⟩ := bank p S 0 y
   exact ⟨z,((c.thenGo (v.rd y)).thenGo k).thenGo (l1.extra _ _)⟩
 | succ n =>
   rw [eq] at b
   have e := bo (al b)
   have ok : ∃ r, Walk (loan 5 ⬝ x) x (cap p S) A [] r := by
     match n with
     | 0 => exact ⟨_,Hop137.ordinary 3 (pop (al e))⟩
     | 1 => exact ⟨_,bo (al (bo (al (pop (al (bo (al e)))))))⟩
     | 2 => exact ⟨_,bo (al (pop (al (bo (al (bo (al e)))))))⟩
     | 3 => exact ⟨_,pop (al (bo (al (bo (al (bo (al e)))))))⟩
     | _+4 => exact ⟨_,bo (al (bo (al (bo (al (bo (al e)))))))⟩
   obtain ⟨_,y,c,l1,_⟩ := ok
   exact ⟨y,c.thenGo (l1.normal y)⟩
#print axioms test
def command := Feedback.branch (loan 5) (ink true) (ink false)
def drive := perm command
def session (a : Bits) (x : Term) := Next x drive ∧ Live drive a x
def input (a : Bits) := Routes60.seed drive (cap drive S) [] (load a)
def extend (a : Bits) := a ++ edits (report a)
def word (a : Bits) : Nat → Bits
 | 0 => a
 | j+1 => extend (word a j)
theorem emit (b : Bool) (h : Next x p) (e : Live p a x) :
 ∃ z, Go (ink b ⬝ x) p (t z) ∧ Next z p ∧ Live p (a++edits b) z := by
 obtain ⟨r,j,k⟩ := e
 obtain ⟨z,g,l,u⟩ := Wire.write (mirror b) (pay b)
    (show Go (ink b ⬝ x) (ink b) x from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left p [] x from h) k
 exact ⟨z,g.thenGo (l z),l,prepend b r,append b j,u⟩
theorem stage (h : session a x) :
 ∃ z k, 12 ≤ k ∧ Pre k (command ⬝ x) drive (t z) ∧ session (extend a) z := by
 have g := Feedback.via (ink true) (ink false) x
 obtain ⟨v,e⟩ := test (via h.2 g)
 obtain ⟨y,j,l,d,c,v1⟩ := Feedback.timedChoice (loan 5) (ink true) (ink false)
    x drive S v (report a) h.1 e (Wire.safe (mirror true) (pay true) _)
 rw [show (if report a then ink true else ink false) = ink (report a) by cases report a <;> rfl] at d
 obtain ⟨z,⟨k,s⟩,j1,k1⟩ := emit (report a) c (via h.2 v1)
 exact ⟨z,j+k,by omega,Preserve.timed d s,j1,k1⟩
theorem cycle (h : session a x) :
 ∃ z k, 15 ≤ k ∧ Pre k (drive ⬝ t x) drive (t z) ∧ session (extend a) z := by
 have b : session a (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
    via h.2 ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩⟩
 obtain ⟨z,k,g,d,r⟩ := stage b
 exact ⟨z,3+k,by omega,Preserve.timed (show Pre 3 (drive ⬝ t x) command (relay x)
   from fun _ => ⟨_,rfl⟩) d,r⟩
theorem forever (a : Bits) (j : Nat) :
 ∃ z k, 15*j ≤ k ∧ Pre k (input a) drive (t z) ∧ session (word a j) z := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start drive (cap drive S) [] (load a)
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨x,i,by simp,e,k,load a,init a,r⟩
 | succ j ih =>
   obtain ⟨x,i,h,d,r⟩ := ih
   obtain ⟨z,k,g,c,s⟩ := cycle r
   exact ⟨z,i+k,by omega,Preserve.timed d c,s⟩
theorem factor (a : Bits) :
 value (extend a) = if value a = 0 then 1 else value a - 1 := by
 unfold extend report
 split <;> rename_i h
 · rw [show decide (value a = 0) = true by simp [h]]
   simp only [value,List.foldl_append]
   unfold value at h
   rw [h]; rfl
 · rw [show decide (value a = 0) = false by simp [h]]
   simp [value,edits,delta3,show a.foldl delta3 0 ≠ 0 from h]
#print axioms forever
#print axioms factor
theorem contrast :
 RestoreLog.val [true,false] = RestoreLog.val [false] ∧
 report [true,false] ≠ report [false] := by decide
theorem periodic (a : Bits) (j : Nat) :
 value (word a (value a + 2*j)) = 0 ∧ value (word a (value a + 2*j+1)) = 1 := by
 have down (i : Nat) (h : i ≤ value a) : value (word a i) = value a-i := by
   induction i with
   | zero => rfl
   | succ i ih => rw [word,factor,ih (by omega)]; split <;> omega
 induction j with
 | zero =>
   have k : value (word a (value a)) = 0 := by rw [down _ (by omega),Nat.sub_self]
   simp [word,factor,k]
 | succ j ih =>
   rw [Nat.mul_succ,← Nat.add_assoc]
   have k : value (word a (value a + 2*j+2)) = 0 := by rw [word,factor,ih.2]; rfl
   exact ⟨k,by rw [word,factor,k]; rfl⟩
#print axioms periodic
end Inject143
namespace Stack143
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog Inject143
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {u p q x z : Term} {l r w : Wd} {a : Bits} {m n : Nat}
def token := gate 0 [b0]
def write1 := op A [a0,token,a0]
def block (b : Bool) := if b then [token,a0] else [a0]
def pile (a : Bits) := a.flatMap block
theorem tokPay : pays 0 [b0] := fun h => bl h
theorem put1 (g : Walk u p q A (write1::l) r) :
 Walk u p q A l (token::a0::r) := by
 have k := ao (takeA (i:=A) (w:=[a0,token,a0]) g)
 have j := clear tokPay (takeA (i:=A) (w:=body 0 [b0]) k)
 exact ao (ao (bo (al j)))
theorem read1 (g : Walk u p q B l (token::a0::r)) :
 Walk u p q A l r := ao (bo (al (clear tokPay (takeB (i:=A) (w:=body 0 [b0]) g))))
theorem drop (b : Bool) (g : Walk u p q A (b0::l) (block b ++ r)) :
 Walk u p q A l r := by
 cases b
 · exact bo (al g)
 · exact read1 (al g)
theorem check (b : Bool) (g : Walk u p q A (g0::l) (block b ++ r)) :
 Walk u p q A l (if b then r else a0 :: r) := by
 cases b
 · exact skip g
 · exact ao (read1 (al (inject tokPay g)))
#print axioms check
theorem tx (g : Walk u p q B l (write1::r)) :
 Walk u p q A l (token::a0::r) := by
 have k := ao (takeB (i:=A) (w:=[a0,token,a0]) g)
 have j := clear tokPay (takeA (i:=A) (w:=body 0 [b0]) k)
 exact ao (ao (bo (al j)))
theorem clearAt (h : At u p q A (body 0 [b0] ++ l) (body 0 [b0] ++ r)) :
 At u p q A (b0::a0::l) r := ra (rb (rb (lb h)))
theorem eatAt (g : At u p q B l (token::a0::r)) :
 At u p q A l r := la (ra (lb (clearAt (rightStep (i:=A) (w:=body 0 [b0]) g))))
theorem mirror1 : Mirror 2 [write1] := by
 intro u p q l r g
 have j := clearAt (left (i:=A) (w:=body 0 [b0]) (la (rightStep (i:=A) (w:=[a0,token,a0]) g)))
 exact lb (eatAt (lb (la (la (ra (lb j))))))
theorem pay1 : Wire.Pay 1 0 [write1] := by
 intro u p q l r g
 have j := clearAt (left (i:=A) (w:=body 0 [b0]) (la (left (i:=A) (w:=[a0,token,a0]) g)))
 exact eatAt (lb (la (la (ra (lb j)))))
inductive Op where
 | put (b : Bool)
 | remove
 | inspect
open Op
def code : Op → Wd
 | Op.put true => [write1]
 | Op.put false => [P]
 | remove => [b0]
 | inspect => [g0,b0]
def fee : Op → Nat | Op.put _ => 1 | _ => 0
def width : Op → Nat | Op.put _ => 2 | _ => 0
def padding : Op → Nat | Op.put _ => 0 | _ => 1
theorem mirrorOp (o : Op) : Mirror (width o) (code o) := by
 match o with
 | Op.put true => exact @mirror1
 | Op.put false => exact @Wire.giveMirror 1
 | remove => exact @Wire.lMirror
 | inspect => exact @Wire.glMirror
theorem payOp (o : Op) : Wire.Pay (fee o) (padding o) (code o) := by
 match o with
 | Op.put true => exact @pay1
 | Op.put false => exact @Wire.givePay 1
 | remove => exact @Wire.lPay
 | inspect => exact @Wire.glPay
theorem shadow (o : Op) : pays (width o) (code o) := by
 match o with
 | Op.put true =>
   intro u p q l r g
   exact al (read1 (al (tx g)))
 | Op.put false => exact @payGive 1
 | remove => exact @tokPay
 | inspect => exact @payDec
def doc (o : Op) := wire (width o) (code o) :: ls (fee o)
def pen (o : Op) := sender (fee o) (width o) (padding o) (code o)
def archive (v : List Op) := v.reverse.flatMap doc
def prog (v : List Op) := v.flatMap code
theorem fetch (o : Op) (h : Walk u p q B l (doc o ++ r)) :
 Walk u p q B (code o ++ l) r := by
 have g := takeB (i:=B) (w:=mid (width o) (code o)) (r:=ls (fee o) ++ r) h
 simp only [mid,List.append_assoc] at g
 exact drain (fee o) (shadow o (drain (width o) g))
theorem fetchAll (v : List Op) (h : Walk u p q B l (archive v ++ r)) :
 Walk u p q B (prog v ++ l) r := by
 induction v generalizing r with
 | nil => exact h
 | cons o v ih =>
   rw [archive,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc] at h
   rw [prog,List.flatMap_cons,List.append_assoc]
   exact fetch o (ih h)
#print axioms fetchAll
inductive Run : List Op → Bits → Bits → Prop
 | done (a : Bits) : Run [] a a
 | push {b : Bool} {a : Bits} {v : List Op} {c : Bits} : Run v (b::a) c → Run (Op.put b::v) a c
 | pop {b : Bool} {a : Bits} {v : List Op} {c : Bits} : Run v a c → Run (remove::v) (b::a) c
 | one {b : Bool} {a : Bits} {v : List Op} {c : Bits} : Run v a c → Run (inspect::v) (true::b::a) c
 | zero {b a v c} : Run v (b::a) c → Run (inspect::v) (false::b::a) c
variable {v y : List Op} {c : Bits}
theorem execute (h : Run v a c) (g : Walk u p q A (prog v ++ l) (pile a ++ r)) :
 Walk u p q A l (pile c ++ r) := by
 induction h with
 | done => exact g
 | @push b _ _ _ _ ih =>
   apply ih
   simp only [prog,pile,List.flatMap_cons,List.append_assoc] at g ⊢
   cases b
   · exact ao (takeA (i:=A) (w:=[a0]) g)
   · exact put1 g
 | @pop b _ _ _ _ ih =>
   simp only [prog,pile,List.flatMap_cons,List.append_assoc] at g
   exact ih (drop b g)
 | @one b _ _ _ _ ih =>
   simp only [prog,pile,List.flatMap_cons,List.append_assoc] at g
   exact ih (drop b (check true g))
 | zero _ ih =>
   rw [pile,List.flatMap_cons,List.append_assoc] at g
   exact ih (drop false (check false g))
theorem cat (h : Run v a c) {b : Bits} (g : Run y c b) : Run (v++y) a b := by
 induction h with
 | done => exact g
 | push _ ih => exact .push (ih g)
 | pop _ ih => exact .pop (ih g)
 | one _ ih => exact .one (ih g)
 | zero _ ih => exact .zero (ih g)
def store (a : Bits) (v : List Op) := archive v ++ a0::pile a
def live (p : Term) (a : Bits) (v : List Op) (x : Term) :=
 Right (cap p S) (store a v) x
theorem test (h : live p a v x) (g : Run v a c) :
 ∃ z, Go (loan 1 ⬝ x) x (if c.isEmpty then rho p S z else t z) := by
 have b : Stored x [] x := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
 have k := execOp (i:=B) (w:=ls 1) (show Go (loan 1 ⬝ x) (loan 1) x from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) b h
 have j := bo (fetchAll v (r:=a0 :: pile a) (drain 1 k))
 have e := execute (r:=[]) g (by simpa using j :
    Walk (loan 1 ⬝ x) x (cap p S) A (prog v ++ ls 1) (pile a ++ []))
 cases c with
 | nil =>
   obtain ⟨y,d,l1,r1⟩ := al e
   obtain ⟨z,k⟩ := bank p S 0 y
   exact ⟨z,((d.thenGo ((show Via y (cap p S) from r1).rd y)).thenGo k).thenGo (l1.extra _ _)⟩
 | cons b c =>
   rw [pile,List.flatMap_cons,List.append_assoc] at e
   obtain ⟨y,d,l1,_⟩ := drop b e
   exact ⟨y,d.thenGo (l1.normal y)⟩
#print axioms execute
#print axioms test
def command (f : Bool → Op) := Feedback.branch (loan 1) (pen (f true)) (pen (f false))
def drive (f : Bool → Op) := perm (command f)
def session (f : Bool → Op) (a : Bits) (v : List Op) (x : Term) :=
 Next x (drive f) ∧ live (drive f) a v x
def input (f : Bool → Op) (a : Bits) (v : List Op) :=
 Routes60.seed (drive f) (cap (drive f) S) [] (store a v)
variable {f : Bool → Op}
theorem emit (o : Op) (h : Next x p) (e : live p a v x) :
 ∃ z, Go (pen o ⬝ x) p (t z) ∧ Next z p ∧ live p a (v++[o]) z := by
 obtain ⟨z,g,b,d⟩ := Wire.write (mirrorOp o) (payOp o)
    (show Go (pen o ⬝ x) (pen o) x from ⟨0,fun _ => ⟨_,rfl⟩⟩) (show Left p [] x from h) e
 refine ⟨z,g.thenGo (b z),b,?_⟩
 unfold live store
 rw [archive,List.reverse_append,List.flatMap_append,List.append_assoc]
 simpa [doc,store,archive] using d
theorem stage (h : session f a v x) (r : Run v a c) :
 ∃ z k, 12 ≤ k ∧ Pre k (command f ⬝ x) (drive f) (t z) ∧ session f a (v++[f c.isEmpty]) z := by
 have g := Feedback.via (pen (f true)) (pen (f false)) x
 obtain ⟨w,e⟩ := test (show live (drive f) a v _ from passR g h.2) r
 obtain ⟨y,j,l,d,c1,v1⟩ := Feedback.timedChoice (loan 1) (pen (f true)) (pen (f false))
    x (drive f) S w c.isEmpty h.1 e (Wire.safe (mirrorOp _) (payOp _) _)
 rw [show (if c.isEmpty then pen (f true) else pen (f false)) = pen (f c.isEmpty)
     by cases c.isEmpty <;> rfl] at d
 obtain ⟨z,⟨k,s⟩,j1,k1⟩ := emit (f c.isEmpty) c1 (show live (drive f) a v y from passR v1 h.2)
 exact ⟨z,j+k,by omega,Preserve.timed d s,j1,k1⟩
theorem cycle (h : session f a v x) (r : Run v a c) :
 ∃ z k, 15 ≤ k ∧ Pre k (drive f ⬝ t x) (drive f) (t z) ∧ session f a (v++[f c.isEmpty]) z := by
 have b : session f a v (relay x) :=
   ⟨fun i => (show Go (relay x ⬝ t i) x (t i) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 i),
    passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 obtain ⟨z,k,g,d,r1⟩ := stage b r
 exact ⟨z,3+k,by omega,Preserve.timed (show Pre 3 (drive f ⬝ t x) (command f) (relay x)
   from fun _ => ⟨_,rfl⟩) d,r1⟩
def deletes (n : Nat) := List.replicate n Op.remove
theorem removeMany (a b : Bits) : Run (deletes a.length) (a++b) b := by
 induction a with
 | nil => exact .done _
 | cons _ _ ih => exact .pop ih
def probe (m n : Nat) := deletes m ++ [inspect] ++ deletes n
theorem select (a w : Bits) (b : Bool) :
 Run (probe a.length w.length) (a ++ b :: (w ++ [false])) (if b then [] else [false]) := by
 unfold probe
 rw [List.append_assoc]
 apply cat (removeMany _ _)
 cases b
 · cases w with
   | nil => exact .zero (.done _)
   | cons i w => exact .zero (removeMany (i::w) [false])
 · cases w with
   | nil => exact .one (.done _)
   | cons i w =>
     apply Run.one
     have h := removeMany (w++[false]) []
     simpa using h
#print axioms cycle
#print axioms select
def build (a : Bits) := a.reverse.map Op.put
theorem buildRun (a : Bits) : Run (build a) [] a := by
 induction a with
 | nil => exact .done _
 | cons b a ih =>
   rw [build,List.reverse_cons,List.map_append]
   exact cat ih (.push (.done _))
def query (a w : Bits) (b : Bool) :=
 build (a ++ b :: (w ++ [false])) ++ probe a.length w.length
def residue (b : Bool) : Bits := if b then [] else [false]
def choose (b : Bool) := if b then Op.put false else Op.remove
def phase (b : Bool) : Nat → Bool
 | 0 => b
 | j+1 => !phase b j
def hist (v : List Op) (b : Bool) : Nat → List Op
 | 0 => v
 | j+1 => hist v b j ++ [choose (phase b j)]
theorem runHist (a w : Bits) (b : Bool) (j : Nat) :
 Run (hist (query a w b) b j) [] (residue (phase b j)) := by
 induction j with
 | zero => exact cat (buildRun _) (select _ _ _)
 | succ j ih =>
   rw [hist,phase]
   apply cat ih
   cases phase b j
   · exact .pop (.done _)
   · exact .push (.done _)
theorem recurrent (a w : Bits) (b : Bool) (j : Nat) :
 ∃ z k, 15*j ≤ k ∧ Pre k (input choose [] (query a w b)) (drive choose) (t z) ∧
   session choose [] (hist (query a w b) b j) z := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start (drive choose) (cap (drive choose) S) [] (store [] (query a w b))
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨x,i,by simp,e,k,r⟩
 | succ j ih =>
   obtain ⟨x,i,h,d,r⟩ := ih
   obtain ⟨z,k,g,c,s⟩ := cycle r (runHist a w b j)
   have eq : (residue (phase b j)).isEmpty = phase b j := by cases phase b j <;> rfl
   rw [eq] at s
   exact ⟨z,i+k,by omega,Preserve.timed d c,s⟩
theorem separated (j : Nat) : choose (phase true j) ≠ choose (phase false j) := by
 have h : phase true j = !(phase false j) := by
   induction j with
   | zero => rfl
   | succ j ih => rw [phase,phase,ih]
 rw [h]
 cases phase false j <;> simp [choose]
open Rank in
theorem pure (f : Bool → Op) (v : List Op) : Closed (input f [] v) := by
 have ct : Closed token := cleanOp A (by simp [Inject143.body])
 have cw : Closed write1 := cleanOp A (by simp [ct])
 have cg : Closed g0 := cleanOp C (by simp)
 have cp : Closed P := cleanOp A (clOs _)
 have cc (o : Op) : Clean (code o) := by
   match o with
   | Op.put true => simp [code,cw]
   | Op.put false => simp [code,cp]
   | Op.remove => simp [code]
   | Op.inspect => simp [code,cg]
 have cf (o : Op) : Closed (wire (width o) (code o)) := cleanOp B (by simp [mid,cc])
 have ci (o : Op) : Closed (pen o) := cleanOp A (by simp [Grove.payload,cf])
 have cl : Closed (loan 1) := cleanOp B (clLs _)
 have cd : Closed (drive f) := by
   simp [drive,command,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,ci,cl,T]
 have cb : Closed (cap (drive f) S) := by simp [cap,d,s,t,Head45.w,Closed,cd]
 have ls1 (l : List Op) : Clean (l.flatMap doc) := by induction l <;> simp [doc, *]
 have z (l : Wd) (h : Clean l) : Closed (cells l (cap (drive f) S)) := by
   induction l with
   | nil => exact cb
   | cons g l ih =>
     rw [clCons] at h
     simp [cells,cell,delta,t,Closed,h.1,ih h.2]
 have k := z (store [] v) (by simp [store,archive,pile,ls1])
 change Closed (o ⬝ plain (drive f) (cells (store [] v) (cap (drive f) S)))
 simp [o,plain,t,Closed,f0,cd,k]
#print axioms recurrent
#print axioms separated
#print axioms pure
theorem onlyPush {b : Bool} (h : Run [Op.put b] a c) : c = b::a := by
 cases h with
 | push g => cases g; rfl
theorem emptyStep {o : Op} (h : Run [o] [] c) : ∃ b, c = [b] := by
 cases h with
 | push g => cases g; exact ⟨_,rfl⟩
theorem singleStep {o : Op} {b : Bool} (h : Run [o] [b] c)
 (e : ∀ i, o ≠ Op.put i) : c = [] := by
 cases h with
 | push g => exact False.elim (e _ rfl)
 | pop g => cases g; rfl
theorem periodicChoices (f : Bool → Op) (s : Nat → Bits)
 (h : ∀ i, Run [f (s i).isEmpty] (s i) (s (i+1))) :
 ∃ n, ∀ j, n ≤ j → f (s (j+2)).isEmpty = f (s j).isEmpty := by
 by_cases he : ∃ i, s i = []
 · obtain ⟨i,e⟩ := he
   by_cases hp : ∃ b, f false = Op.put b
   · obtain ⟨b,hb⟩ := hp
     have k : ∀ j, i+1 ≤ j → (s j).isEmpty = false := by
       intro j l
       induction l with
       | refl =>
         have a := h i
         rw [e] at a
         obtain ⟨_,r⟩ := emptyStep a
         rw [r]; rfl
       | @step j _ ih =>
         have u := h j
         rw [ih,hb] at u
         rw [onlyPush u]; rfl
     exact ⟨i+1,fun j l => by rw [k j l,k (j+2) (by omega)]⟩
   · have np : ∀ b, f false ≠ Op.put b := fun b g => hp ⟨b,g⟩
     have two (j : Nat) (k : s j = []) : s (j+2) = [] := by
       have b := h j
       rw [k] at b
       obtain ⟨v,r⟩ := emptyStep b
       have u := h (j+1)
       rw [r] at u
       exact singleStep u np
     have k (j : Nat) (l : i ≤ j) : s j = [] ∨ s (j+1) = [] := by
       induction l with
       | refl => exact Or.inl e
       | @step j _ ih => exact ih.elim (fun a => Or.inr (two j a)) Or.inl
     refine ⟨i,fun j l => ?_⟩
     rcases k j l with a|a
     · rw [two j a,a]
     · have b := h (j+1)
       rw [a] at b
       obtain ⟨v,r⟩ := emptyStep b
       have hh : (s j).isEmpty = false := by
         cases u : s j with
         | nil =>
           have d := h j
           rw [u] at d
           obtain ⟨_,r'⟩ := emptyStep d
           rw [a] at r'
           contradiction
         | cons => rfl
       rw [hh,show s (j+2) = [v] from r]; rfl
 · have k (j : Nat) : (s j).isEmpty = false := by
     cases e : s j with
     | nil => exact False.elim (he ⟨j,e⟩)
     | cons => rfl
   exact ⟨0,fun j _ => by rw [k j,k (j+2)]⟩
#print axioms periodicChoices
end Stack143
namespace Stack143
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
theorem reached (a w : Bits) (b : Bool) (j : Nat) :
 ∃ y k, 15*(j+1) ≤ k ∧ Pre k (input choose [] (query a w b)) (pen (choose (phase b j))) y := by
 obtain ⟨x,i,r,e,h⟩ := recurrent a w b j
 have u : session choose [] (hist (query a w b) b j) (relay x) :=
   ⟨fun l => (show Go (relay x ⬝ t l) x (t l) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 l),
    passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 have g := Feedback.via (pen (choose true)) (pen (choose false)) (relay x)
 obtain ⟨z,s⟩ := test (show live (drive choose) [] (hist (query a w b) b j) _ from passR g u.2) (runHist a w b j)
 rw [show (residue (phase b j)).isEmpty = phase b j by cases phase b j <;> rfl] at s
 obtain ⟨y,m,d,f,_⟩ := Feedback.timedChoice (loan 1) (pen (choose true)) (pen (choose false)) (relay x) (drive choose) S z (phase b j) u.1 s (Wire.safe (mirrorOp _) (payOp _) _)
 rw [show (if phase b j then pen (choose true) else pen (choose false)) = pen (choose (phase b j)) by cases phase b j <;> rfl] at f
 exact ⟨y,i+(3+m),by omega,Preserve.timed e (Preserve.timed (show Pre 3 (drive choose ⬝ t x) (command choose) (relay x) from fun _ => ⟨_,rfl⟩) f)⟩
#print axioms reached
end Stack143
