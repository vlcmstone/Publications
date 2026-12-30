import Wire
import Archive
namespace DoubleLog
open Head45 Head45.Term Return47 Routes60 Dir
set_option maxHeartbeats 6000000
structure Follow (x y : Term) : Prop where
  normal : ∀ j, Go (x ⬝ t j) y (t j)
  extra : ∀ a b, Go (x ⬝ Bank49.rho a S b) y (Bank49.rho a S b)
theorem Follow.chain {x y z : Term} (g : Follow x y) (a : Follow y z) : Follow x z :=
  ⟨fun v => (g.normal v).thenGo (a.normal v),fun v w => (g.extra v w).thenGo (a.extra v w)⟩
def Stored (p : Term) : Wd → Term → Prop
 | [],x => Follow x p
 | g::l,x => ∃ y, Follow x (cell g y) ∧ Stored p l y
def Walk (u p q : Term) (i : Dir) (l r : Wd) :=
  ∃ x, Go u x (send i x) ∧ Stored p l x ∧ Right q r x
variable {u p q x y : Term} {l r : Wd} {i : Dir} {w : Wd}
theorem passStored (g : Follow x y) (a : Stored p l y) : Stored p l x := by
  cases l with
  | nil => exact g.chain a
  | cons _ l =>
    obtain ⟨z,k,f⟩ := a
    exact ⟨z,g.chain k,f⟩
theorem pushStored (w : Wd) (a : Stored p l x) : Stored p (w++l) (cells w x) := by
  induction w with
  | nil => exact a
  | cons _ w ih => exact ⟨_,⟨fun _ => ⟨0,fun js => ⟨js,rfl⟩⟩,fun _ _ => ⟨0,fun js => ⟨js,rfl⟩⟩⟩,ih⟩
theorem execOp (f : Go u (op i w) x) (a : Stored p l x) (b : Right q r x) :
    Walk u p q i (w++l) (w++r) := by
  have h (z : Term) : Go (cmd i ⬝ z) z (send i z) := by
    cases i
    · exact ⟨3,fun _ => ⟨_,rfl⟩⟩
    · exact ⟨25,fun _ => ⟨_,rfl⟩⟩
    · exact ⟨22,fun _ => ⟨_,rfl⟩⟩
  exact ⟨_,(f.thenGo (fold _ _ _)).thenGo (h _),pushStored _ a,pushR _ b⟩
theorem takeA (a : Walk u p q A (op i w::l) r) : Walk u p q i (w++l) (w++r) := by
  obtain ⟨x,g,⟨y,h,f⟩,b⟩ := a
  have j : Go (cell (op i w) y ⬝ t x) (op i w) (view y (t x)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  exact execOp ((g.thenGo (h.normal x)).thenGo j) (passStored ⟨fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩ f)
    (passR (viewVia _ _) b)
theorem takeB (a : Walk u p q B l (op i w::r)) : Walk u p q i (w++l) (w++r) := by
  obtain ⟨x,g,b,⟨y,h,f⟩⟩ := a
  have j : Go (cell (op i w) y ⬝ d x) (op i w) (view y (d x)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  have k : Via (view y (d x)) y := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
  exact execOp ((g.thenGo (h.rd x)).thenGo j) (passStored ⟨fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩ b) (passR k f)


open Indexed Bank49 Grove
theorem al (h : Walk u p q A (b0::l) r) : Walk u p q B l r := takeA (w:=[]) h
theorem ao (h : Walk u p q A (a0::l) r) : Walk u p q A l r := takeA (w:=[]) h
theorem bl (h : Walk u p q B l (b0::r)) : Walk u p q B l r := takeB (w:=[]) h
theorem bo (h : Walk u p q B l (a0::r)) : Walk u p q A l r := takeB (w:=[]) h
theorem drain (n : Nat) (h : Walk u p q B l (ls n ++ r)) : Walk u p q B l r := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (bl h)
theorem pairW (n : Nat) (h : Walk u p q B (ls n ++ l) (Indexed.os n ++ r)) :
    Walk u p q B l r := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (al (bo h))
theorem zeros (n : Nat) (h : Walk u p q A (Indexed.os n ++ l) r) : Walk u p q A l r := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (ao h)
def cmdW (k : Nat) (b : Bool) := if b then give k else b0
def debt (k : Nat) (b : Bool) := if b then k else 0
def cost (k : Nat) (b : Bool) := if b then k+1 else 0
def entry (k : Nat) (b : Bool) :=
  wire (cost k b) [cmdW k b] :: ls (debt k b)
def writer (k : Nat) (b : Bool) :=
  sender (debt k b) (cost k b) (if b then 0 else 1) [cmdW k b]
theorem load (k : Nat) (b : Bool) (h : Walk u p q B l (entry k b ++ r)) :
    Walk u p q B (cmdW k b::l) r := by
  cases b
  · exact bl (takeB (i:=B) (w:=[b0]) h)
  · have f := takeB (i:=B) (w:=mid (k+1) [give k]) (r:=ls k ++ r) h
    simp only [mid,List.append_assoc,List.singleton_append] at f
    have e := takeB (i:=A) (w:=Indexed.os k) (drain (k+1) f)
    exact drain k (pairW k (al (zeros k e)))
def log (k : Nat) (a : Bits) := a.reverse.flatMap (entry k)
theorem cat (k : Nat) (a b : Bits) : log k (a++b) = log k b ++ log k a := by
  simp [log]
theorem fetch (k : Nat) (a : Bits) (h : Walk u p q B l (log k a ++ r)) :
    Walk u p q B (a.map (cmdW k) ++ l) r := by
  induction a generalizing r with
  | nil => exact h
  | cons b a ih =>
    rw [log,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc] at h
    exact load k b (ih h)
inductive Valid (k : Nat) : Bits → Nat → Prop
 | empty : Valid k [] 0
 | up {a n} : Valid k a n → Valid k (a++[true]) (k+n)
 | down {a n} : Valid k a (n+1) → Valid k (a++[false]) n
variable {k n : Nat} {a : Bits}
theorem replay (h : Valid k a n) (f : Walk u p q A (a.map (cmdW k) ++ l) r) :
    Walk u p q A l (Indexed.os n ++ r) := by
  induction h generalizing l with
  | empty => exact f
  | up h ih =>
    rw [List.map_append,List.append_assoc] at f
    rw [Indexed.os,addLs,List.append_assoc]
    exact zeros _ (takeA (i:=A) (w:=Indexed.os k) (ih f))
  | down h ih =>
    rw [List.map_append,List.append_assoc] at f
    exact bo (al (ih f))
def ctl (k : Nat) := perm (Feedback.branch (loan 1) (writer k true) (writer k false))
def bankEnd (k : Nat) := cap (ctl k) S
def init (k : Nat) (w : Bits) := Routes60.seed (ctl k) (bankEnd k) [] (log k w ++ [a0])
def Ready (k : Nat) (a : Bits) (x : Term) :=
  Next x (ctl k) ∧ Right (bankEnd k) (log k a ++ [a0]) x
def test (k : Nat) (x : Term) := Feedback.guard (writer k true) (writer k false) (relay x)
def due (n : Nat) := decide (n=0)
theorem beginRead (h : Ready k a x) :
    Walk (loan 1 ⬝ test k x) (test k x) (bankEnd k) B [b0] (log k a ++ [a0]) := by
  let t1 := test k x
  have v : Via (relay x) x :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have b := passR ((Feedback.via (writer k true) (writer k false) _).chain v) h.2
  have d : Stored t1 [] t1 := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
  exact bl (execOp (i:=B) (w:=[b0]) (show Go (loan 1 ⬝ t1) (loan 1) t1 from
    ⟨0,fun _ => ⟨_,rfl⟩⟩) d b)
theorem decideRead (h : Ready k a x) (ha : Valid k a n) :
    ∃ z, Go (loan 1 ⬝ test k x) (test k x) (if due n then rho (ctl k) S z else t z) := by
  have e := al (replay ha (bo (fetch k a (beginRead h))))
  cases n with
  | zero =>
    obtain ⟨y,g,f,b⟩ := e
    have d : Via y (cap (ctl k) S) := b
    obtain ⟨v,j⟩ := bank (ctl k) S 0 y
    exact ⟨v,((g.thenGo (d.rd y)).thenGo j).thenGo (f.extra _ _)⟩
  | succ n =>
    obtain ⟨y,g,f,_⟩ := bo e
    exact ⟨y,g.thenGo (f.normal y)⟩
theorem commit (b : Bool) (g : Go u (writer k b) x)
    (lf : Next x (ctl k)) (ri : Right (bankEnd k) (log k a ++ [a0]) x) :
    ∃ y, Go u (ctl k) (t y) ∧ Ready k (a++[b]) y := by
  have f : Left (ctl k) [] x := lf
  have j : At u (ctl k) (bankEnd k) A [] (entry k b ++ (log k a ++ [a0])) := by
    cases b
    · exact Wire.write Wire.lMirror Wire.lPay g f ri
    · exact Wire.write (Wire.giveMirror k) (Wire.givePay k) g f ri
  obtain ⟨z,d,l1,r1⟩ := j
  refine ⟨z,d.thenGo (l1 z),l1,?_⟩
  rw [cat,List.append_assoc]
  simpa [log] using r1
theorem step (h : Ready k a x) (ha : Valid k a n) :
    ∃ z i, 15 ≤ i ∧ Pre i (ctl k ⬝ t x) (ctl k) (t z) ∧ Ready k (a++[due n]) z := by
  obtain ⟨z,g⟩ := decideRead h ha
  have back : Next (relay x) (ctl k) :=
    fun a => (show Go (relay x ⬝ t a) x (t a) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 a)
  have st : Pre 3 (ctl k ⬝ t x) (Feedback.branch (loan 1) (writer k true) (writer k false)) (relay x) :=
    fun _ => ⟨_,rfl⟩
  obtain ⟨y,j,hj,d,l1,r1⟩ := Feedback.timedChoice (loan 1) (writer k true) (writer k false)
    (relay x) (ctl k) S z (due n) back g (Wire.safe (Wire.giveMirror k) (Wire.givePay k) _)
  have v : Via (relay x) x :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  let sel := if due n then writer k true else writer k false
  have g1 : Go (sel ⬝ y) (writer k (due n)) y := by
    unfold sel; cases due n <;> exact ⟨0,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨w,⟨t1,f⟩,r⟩ := commit (due n) g1 l1 (passR (r1.chain v) h.2)
  exact ⟨w,3+j+t1,by omega,Preserve.timed (Preserve.timed st d) f,r⟩
theorem extendValid (ha : Valid k a n) : ∃ m, Valid k (a++[due n]) m := by
  cases n
  · exact ⟨_,.up ha⟩
  · exact ⟨_,.down ha⟩
theorem forever (ha : Valid k a n) (j : Nat) :
    ∃ b : Bits, ∃ m x i, j=b.length ∧ Valid k (a++b) m ∧ 15*j ≤ i ∧
      Pre i (init k a) (ctl k) (t x) ∧ Ready k (a++b) x := by
  induction j with
  | zero =>
    obtain ⟨x,⟨i,f⟩,lf,ri⟩ := start (ctl k) (bankEnd k) [] (log k a ++ [a0])
    obtain ⟨l,g⟩ := lf x
    refine ⟨[],n,x,i+l,rfl,?_,by omega,Preserve.timed f g,?_⟩
    · simpa using ha
    · rw [List.append_nil]; exact ⟨lf,ri⟩
  | succ j ih =>
    obtain ⟨b,m,x,i,e,h,lo,g,f⟩ := ih
    obtain ⟨y,l,u,r,s⟩ := step f h
    obtain ⟨v,d⟩ := extendValid h
    refine ⟨b++[due m],v,y,i+l,by simp [e],?_,by omega,Preserve.timed g r,?_⟩
    · rwa [← List.append_assoc]
    · rwa [← List.append_assoc]
theorem weight (k : Nat) (a : Bits) : a.length ≤ (log k a).length := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons b a ih =>
    change (b::a).length ≤ (log k ([b]++a)).length
    rw [cat,List.length_append,List.length_cons]
    have h : 0 < (log k [b]).length := by simp [log,entry]
    omega
theorem both (ha : Valid k a n) (j : Nat) :
    ∃ g, ∃ l r : Wd, ∃ i x, j ≤ l.length ∧ j ≤ r.length ∧ 15*j ≤ i ∧
      Pre i (init k a) x (d x) ∧ Stored g l x ∧ Right (bankEnd k) r x := by
  obtain ⟨b,m,y,u,e,_,lo,g,f⟩ := forever ha (j+j)
  let z := relay y
  have rel : Next z (ctl k) :=
    fun a => (show Go (z ⬝ t a) y (t a) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (f.1 a)
  have v : Via z y :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have h : Pre 15 (ctl k ⬝ t y) (loan 1) (test k y) := fun _ => ⟨_,rfl⟩
  have t1 := beginRead f
  have split : a++b = (a++b.take j)++b.drop j := by simp
  rw [split,cat,List.append_assoc] at t1
  obtain ⟨x,⟨i,t2⟩,lf,rr⟩ := fetch k (b.drop j) t1
  refine ⟨_,_,_,u+15+i,x,?_,?_,by omega,Preserve.timed (Preserve.timed g h) t2,lf,rr⟩
  · simp only [List.length_append,List.length_map,List.length_drop]; omega
  · have w := weight k (a++b.take j)
    simp only [List.length_append,List.length_take] at w ⊢
    omega
open Rank in
theorem closed (k : Nat) (a : Bits) : Closed (init k a) := by
  have gc (b : Bool) : Closed (cmdW k b) := by
    cases b
    · exact clL
    · exact cleanOp A (clOs _)
  have wc (b : Bool) : Closed (wire (cost k b) [cmdW k b]) :=
    cleanOp B (by simp [mid,gc])
  have wr (b : Bool) : Closed (writer k b) :=
    cleanOp A (by simp [Grove.payload,wc])
  have c1 : Closed (loan 1) := cleanOp B (clLs _)
  have c : Closed (ctl k) := by
    simp [ctl,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,wr,c1,T]
  have bc : Closed (bankEnd k) := by
    simp [bankEnd,cap,d,s,t,Head45.w,Closed,c]
  have ls1 (l : Bits) : Clean (l.flatMap (entry k)) := by
    induction l <;> simp [entry, *]
  have z (l : Wd) (h : Clean l) : Closed (cells l (bankEnd k)) := by
    induction l with
    | nil => exact bc
    | cons g l ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have t1 := z (log k a ++ [a0]) (by simp [log,ls1])
  simp [init,Routes60.seed,plain,t,o,f0,Closed,cells,c,t1]
#print axioms step
#print axioms forever
#print axioms both
#print axioms closed
end DoubleLog
