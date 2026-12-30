import DoubleLog
namespace RestoreLog
open Head45 Head45.Term Return47 Routes60 Dir Indexed Bank49 Grove DoubleLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x : Term} {l r : Wd} {i : Dir} {w : Wd}
theorem see (a : Walk u p q C l (op i w::r)) :
    Walk u p q i (w++l) (w++op i w::r) := by
  obtain ⟨x,g,b,⟨y,h,f⟩⟩ := a
  have j : Go (cell (op i w) y ⬝ e x) (op i w) (view y (e x)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  have k : Via (view y (e x)) x := ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
  exact execOp ((g.thenGo (h.re x)).thenGo j)
    (passStored ⟨fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨8,fun _ => ⟨_,rfl⟩⟩⟩ b)
    (passR k ⟨y,h,f⟩)
def P := give 1
def dec := [g0,b0]
def script (b : Bool) := if b then [P] else dec
def record (b : Bool) := if b then entry 1 true else [wire 0 dec]
def tape (a : Bits) := a.reverse.flatMap record
def runWord (a : Bits) := a.flatMap script
def stock (n : Nat) := Indexed.os n ++ [P]
def change (n : Nat) (b : Bool) := if b then n+1 else n-1
def val (a : Bits) := a.foldl change 0
theorem cat (a b : Bits) : tape (a++b) = tape b ++ tape a := by
  simp [tape]
theorem one (b : Bool) (a : Walk u p q B l (record b ++ r)) :
    Walk u p q B (script b ++ l) r := by
  cases b
  · have f := takeB (i:=B) (w:=dec) (r:=r) a
    exact bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) f))
  · exact load 1 true a

theorem fetchAll (a : Bits) (h : Walk u p q B l (tape a ++ r)) :
    Walk u p q B (runWord a ++ l) r := by
  induction a generalizing r with
  | nil => exact h
  | cons b a ih =>
    rw [tape,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc] at h
    rw [runWord,List.flatMap_cons,List.append_assoc]
    exact one b (ih h)

theorem doOne (b : Bool) (n : Nat)
    (h : Walk u p q A (script b ++ l) (stock n)) :
    Walk u p q A l (stock (change n b)) := by
  cases b with
  | true => exact ao (takeA (i:=A) (w:=[a0]) h)
  | false =>
    have k := takeA (i:=C) (w:=[]) (l:=b0::l) h
    cases n with
    | zero => exact bo (al (ao (see (i:=A) (w:=[a0]) k)))
    | succ n => exact bo (al (see (i:=A) (w:=[]) k))
theorem replayAll (a : Bits) (n : Nat) (h : Walk u p q A (runWord a ++ l) (stock n)) :
    Walk u p q A l (stock (a.foldl change n)) := by
  induction a generalizing n with
  | nil => exact h
  | cons b a ih =>
    rw [runWord,List.flatMap_cons,List.append_assoc] at h
    exact ih _ (doOne b n h)
def Act := Bool → Option Bool
def idle (b : Bool) := if b then a0 else op B [a0]
def output (f : Act) (b : Bool) : Term :=
  match f b with
  | none => idle b
  | some true => writer 1 true
  | some false => sender 0 0 1 dec
def proc (f : Act) := perm (Feedback.branch (loan 3) (output f true) (output f false))
def bankTail (f : Act) := cap (proc f) S
def data (a : Bits) := tape a ++ [a0,P]
def state (f : Act) (a : Bits) (x : Term) :=
  Next x (proc f) ∧ Right (bankTail f) (data a) x
def input (f : Act) (a : Bits) := seed (proc f) (bankTail f) [] (data a)
def guard (f : Act) (x : Term) := Feedback.guard (output f true) (output f false) (relay x)
def bit (a : Bits) := decide (val a = 0)
variable {f : Act} {a : Bits}

theorem read (h : state f a x) :
    ∃ z, Go (loan 3 ⬝ guard f x) (guard f x)
      (if bit a then rho (proc f) S z else t z) := by
  let g := guard f x
  have v : Via (relay x) x :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have b := passR ((Feedback.via (output f true) (output f false) _).chain v) h.2
  have d0 : Stored g [] g := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
  have j := drain 3 (execOp (i:=B) (w:=ls 3) (show Go (loan 3 ⬝ g) (loan 3) g from
    ⟨0,fun _ => ⟨_,rfl⟩⟩) d0 b)
  have k := bo (fetchAll a (r:=[a0,P]) j)
  have e : Walk (loan 3 ⬝ g) g (bankTail f) A (ls 3) (stock (val a)) := replayAll a 0 k
  unfold bit
  cases eq : val a with
  | zero =>
    rw [eq] at e
    have e1 := ao (takeB (i:=A) (w:=[a0]) (al e))
    obtain ⟨y,c,l1,r1⟩ := al (bo (al e1))
    have d1 : Via y (cap (proc f) S) := r1
    obtain ⟨z,t1⟩ := bank (proc f) S 0 y
    exact ⟨z,((c.thenGo (d1.rd y)).thenGo t1).thenGo (l1.extra _ _)⟩
  | succ n =>
    rw [eq] at e
    have e2 := al (bo (al e))
    have ok : ∃ r, Walk (loan 3 ⬝ g) g (bankTail f) A [] r := by
      cases n with
      | zero => exact ⟨_,bo (al (ao (takeB (i:=A) (w:=[a0]) e2)))⟩
      | succ n =>
        cases n with
        | zero => exact ⟨_,ao (takeB (i:=A) (w:=[a0]) (al (bo e2)))⟩
        | succ n => exact ⟨_,bo (al (bo e2))⟩
    obtain ⟨_,y,c,l1,_⟩ := ok
    exact ⟨y,c.thenGo (l1.normal y)⟩

theorem emit (f : Act) (b : Bool) (g : Go u (output f b) x)
    (lf : Left p l x) (ri : Right q r x) :
    At u p q A l (tape ((f b).toList) ++ r) := by
  unfold output at g
  cases h : f b with
  | none =>
    rw [h] at g
    cases b with
    | true => exact act (i:=A) (w:=[]) g lf ri
    | false => exact la (ra (act (i:=B) (w:=[a0]) g lf ri))
  | some y =>
    rw [h] at g
    cases y with
    | true => exact Wire.write (Wire.giveMirror 1) (Wire.givePay 1) g lf ri
    | false => exact Wire.write Wire.glMirror Wire.glPay g lf ri

theorem safe (f : Act) (x : Term) : Feedback.Safe (output f true) x := by
  intro y _
  obtain ⟨z,g,b,_⟩ := emit f true (show Go (output f true ⬝ y) (output f true) y from
    ⟨0,fun _ => ⟨_,rfl⟩⟩) (show Left y [] y from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Right y [] y from ident _)
  exact ⟨z,g.thenGo (b z)⟩
def next (f : Act) (a : Bits) := a ++ (f (bit a)).toList
def history (f : Act) (a : Bits) : Nat → Bits
 | 0 => a
 | j+1 => next f (history f a j)
def choice (f : Act) (a : Bits) (x : Term) (i : Nat) (y : Term) :=
  Pre i (proc f ⬝ t x) (output f (bit a)) y ∧
  Next y (proc f) ∧ Via y x ∧ state f a y
theorem recover (h : state f a x) : ∃ i y, 15 ≤ i ∧ choice f a x i y := by
  obtain ⟨z,g⟩ := read h
  have back : Next (relay x) (proc f) :=
    fun a => (show Go (relay x ⬝ t a) x (t a) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 a)
  have st : Pre 3 (proc f ⬝ t x) (Feedback.branch (loan 3) (output f true) (output f false))
    (relay x) := fun _ => ⟨_,rfl⟩
  obtain ⟨y,j,hj,d,l1,r1⟩ := Feedback.timedChoice (loan 3) (output f true) (output f false)
    (relay x) (proc f) S z (bit a) back g (safe f _)
  have v : Via (relay x) x :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have eq : (if bit a then output f true else output f false) = output f (bit a) := by
    cases bit a <;> rfl
  rw [eq] at d
  exact ⟨3+j,y,by omega,Preserve.timed st d,l1,r1.chain v,l1,passR (r1.chain v) h.2⟩
theorem step (h : state f a x) :
    ∃ z i, 15 ≤ i ∧ Pre i (proc f ⬝ t x) (proc f) (t z) ∧ state f (next f a) z := by
  obtain ⟨i,y,c,d,l1,_,_,r1⟩ := recover h
  obtain ⟨z,g,k,v⟩ := emit f (bit a)
    (show Go (output f (bit a) ⬝ y) (output f (bit a)) y from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left (proc f) [] y from l1) r1
  obtain ⟨j,e⟩ := g.thenGo (k z)
  refine ⟨z,i+j,by omega,Preserve.timed d e,k,?_⟩
  rw [data,next,cat,List.append_assoc]; exact v
theorem forever (f : Act) (a : Bits) (j : Nat) :
    ∃ i x, 15*j ≤ i ∧ Pre i (input f a) (proc f) (t x) ∧ state f (history f a j) x := by
  induction j with
  | zero =>
    obtain ⟨x,g,k,r⟩ := start (proc f) (bankTail f) [] (data a)
    obtain ⟨i,e⟩ := g.thenGo (k x)
    exact ⟨i,x,by omega,e,k,r⟩
  | succ j ih =>
    obtain ⟨i,x,lo,g,h⟩ := ih
    obtain ⟨y,k,b,d,c⟩ := step h
    exact ⟨i+k,y,by omega,Preserve.timed g d,c⟩
def pairCode (m n : Nat) := List.replicate n true ++ List.replicate m false
theorem amount (m n : Nat) : val (pairCode m n) = n-m := by
  have a (k i : Nat) : (List.replicate k true).foldl change i = i+k := by
    induction k generalizing i <;> simp [List.replicate_succ,change, *] <;> omega
  have b (k i : Nat) : (List.replicate k false).foldl change i = i-k := by
    induction k generalizing i <;> simp [List.replicate_succ,change, *] <;> omega
  simp [val,pairCode,List.foldl_append,a,b]
def keep : Act := fun _ => none
theorem compareForever (m n j : Nat) :
    ∃ i x k y, 15*j ≤ i ∧ Pre i (input keep (pairCode m n)) (proc keep) (t x) ∧
      15 ≤ k ∧ Pre k (proc keep ⬝ t x) (idle (decide (n ≤ m))) y ∧
      Via y x ∧ state keep (pairCode m n) y := by
  have eq : history keep (pairCode m n) j = pairCode m n := by
    induction j <;> simp [history,next,keep, *]
  obtain ⟨i,x,b,c,h⟩ := forever keep (pairCode m n) j
  rw [eq] at h
  obtain ⟨k,y,t1,d,_,v,w⟩ := recover h
  have test : bit (pairCode m n) = decide (n ≤ m) := by
    simp [bit,amount,Nat.sub_eq_zero_iff_le]
  rw [test] at d
  exact ⟨i,x,k,y,b,c,t1,d,v,w⟩
#print axioms recover
#print axioms forever
#print axioms compareForever
open Rank in
theorem closed (f : Act) (a : Bits) : Closed (input f a) := by
  have clp : Closed P := cleanOp A (clOs _)
  have clg : Closed g0 := cleanOp C (by simp)
  have cmd : Closed (cmdW 1 true) := clp
  have w1 : Closed (wire (cost 1 true) [cmdW 1 true]) :=
    cleanOp B (by simp [mid,cmd])
  have w0 : Closed (wire 0 dec) := cleanOp B (by simp [mid,dec,clg])
  have out (b : Bool) : Closed (output f b) := by
    unfold output
    cases f b with
    | none =>
      cases b
      · exact cleanOp B (by simp)
      · exact clO
    | some j =>
      cases j
      · exact cleanOp A (by simp [Grove.payload,w0])
      · exact cleanOp A (by simp [Grove.payload,w1])
  have c1 : Closed (loan 3) := cleanOp B (clLs _)
  have c : Closed (proc f) := by
    simp [proc,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,out,c1,T]
  have bc : Closed (bankTail f) := by
    simp [bankTail,cap,d,s,t,Head45.w,Closed,c]
  have rec1 (b : Bool) : Clean (record b) := by
    cases b <;> simp [record,entry,w0,w1]
  have ls1 (l : Bits) : Clean (l.flatMap record) := by
    induction l <;> simp [*]
  have z (l : Wd) (h : Clean l) : Closed (cells l (bankTail f)) := by
    induction l with
    | nil => exact bc
    | cons g l ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have t1 := z (data a) (by simp [data,tape,ls1,clp])
  simp [input,Routes60.seed,plain,t,o,f0,Closed,cells,c,t1]

def update (f : Act) (n : Nat) :=
  ((f (decide (n=0))).toList).foldl change n
theorem factor (f : Act) (a : Bits) : val (next f a) = update f (val a) := by
  simp [next,bit,val,update,List.foldl_append]
def consume : Act := fun b => if b then none else some false
theorem countdown (m n j : Nat) :
    history consume (pairCode m n) j = pairCode (m + min j (n-m)) n := by
  induction j with
  | zero => simp [history]
  | succ j ih =>
    rw [history,ih,next,bit,amount]
    by_cases h : j < n-m
    · rw [Nat.min_eq_left (by omega : j ≤ n-m),Nat.min_eq_left (by omega : j+1 ≤ n-m)]
      have e : n-(m+j) ≠ 0 := by omega
      simp [consume,e,pairCode,← Nat.add_assoc,List.replicate_succ']
    · rw [Nat.min_eq_right (by omega : n-m ≤ j),Nat.min_eq_right (by omega : n-m ≤ j+1)]
      have e : n-(m+(n-m)) = 0 := by omega
      simp [consume,e]
#print axioms closed
#print axioms factor
#print axioms countdown
end RestoreLog
