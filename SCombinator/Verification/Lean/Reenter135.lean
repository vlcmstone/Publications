import Split134
namespace Reenter135
open Head45 Head45.Term Return47 Routes60 Dir Indexed Bank49 Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x : Term} {l r : Wd} {a : Bits} {f : Act}
theorem twice (b : Bool) (h : Walk u p q C l (record b ++ r)) :
    Walk u p q B (script b ++ (script b ++ l)) r := by
  apply RestoreLog.one b
  cases b
  · have f := see (i:=B) (w:=RestoreLog.dec) (r:=r) h
    exact bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) f))
  · have f := see (i:=B) (w:=mid 2 [give 1]) (r:=b0::r) h
    simp only [mid,List.append_assoc,List.singleton_append] at f
    have e := takeB (i:=A) (w:=Indexed.os 1) (drain 2 f)
    exact pairW 1 (al (zeros 1 e))

def fuel (n : Nat) := Indexed.os n ++ [P,b0]
theorem applyOne (b : Bool) (n : Nat)
    (h : Walk u p q A (script b ++ l) (fuel n)) :
    Walk u p q A l (fuel (change n b)) := by
  cases b with
  | true => exact ao (takeA (i:=A) (w:=[a0]) h)
  | false =>
    have k := takeA (i:=C) (w:=[]) (l:=b0::l) h
    cases n with
    | zero => exact bo (al (ao (see (i:=A) (w:=[a0]) k)))
    | succ n => exact bo (al (see (i:=A) (w:=[]) k))
theorem replay (a : Bits) (n : Nat) (h : Walk u p q A (runWord a ++ l) (fuel n)) :
    Walk u p q A l (fuel (a.foldl change n)) := by
  induction a generalizing n with
  | nil => exact h
  | cons b a ih =>
    rw [runWord,List.flatMap_cons,List.append_assoc] at h
    exact ih _ (applyOne b n h)
def probe := op B [b0,b0,g0]
def mem (a : Bits) := tape a ++ [a0,P,b0]
def checkBit (a : Bits) (b : Bool) := decide (change (val (a++[b])) b = 0)
variable {b : Bool}
theorem test (h : Right (cap p S) (mem (a++[b])) x) :
    ∃ z, Go (probe ⬝ Feedback.guard (output f true) (output f false) x) (Feedback.guard (output f true) (output f false) x)
      (if checkBit a b then rho p S z else t z) := by
  let g := Feedback.guard (output f true) (output f false) x
  have v := passR (Feedback.via (output f true) (output f false) _) h
  have d0 : Stored g [] g := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
  rw [mem,RestoreLog.cat,List.append_assoc,show tape [b] = record b by simp [tape]] at v
  have j := takeB (i:=C) (w:=[]) (bl (bl (execOp (i:=B) (w:=[b0,b0,g0])
    (show Go (probe ⬝ g) probe g from ⟨0,fun _ => ⟨_,rfl⟩⟩) d0 v)))
  have k := bo (fetchAll a (r:=[a0,P,b0]) (twice b (r:=tape a ++ [a0,P,b0]) j))
  have e : Walk (probe ⬝ g) g (cap p S) A [b0,b0,g0] (fuel (change (val (a++[b])) b)) := by
    simp only [RestoreLog.val,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact applyOne b _ (applyOne b _ (replay a 0 k))
  unfold checkBit
  cases eq : change (val (a++[b])) b with
  | zero =>
    rw [eq] at e
    have e1 := ao (takeB (i:=A) (w:=[a0]) (al e))
    have c0 := takeA (i:=C) (w:=[]) (bo (al e1))
    obtain ⟨y,c,l1,r1⟩ := bl (see (i:=B) (w:=[]) c0)
    have d1 : Via y (cap p S) := r1
    obtain ⟨z,t1⟩ := bank p S 0 y
    exact ⟨z,((c.thenGo (d1.rd y)).thenGo t1).thenGo (l1.extra _ _)⟩
  | succ n =>
    rw [eq] at e
    have e2 := al (bo (al e))
    have ok : ∃ r, Walk (probe ⬝ g) g (cap p S) A [] r := by
      cases n with
      | zero => exact ⟨_,see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) (ao (takeB (i:=A) (w:=[a0]) e2)))⟩
      | succ n =>
        have j0 := takeA (i:=C) (w:=[]) (bo e2)
        cases n with
        | zero => exact ⟨_,ao (see (i:=A) (w:=[a0]) j0)⟩
        | succ n => exact ⟨_,see (i:=A) (w:=[]) j0⟩
    obtain ⟨_,y,c,l1,_⟩ := ok
    exact ⟨y,c.thenGo (l1.normal y)⟩
def cmd (f : Act) := Feedback.branch probe (output f true) (output f false)
def Live (q p : Term) (a : Bits) (x : Term) := Next x q ∧ Right (cap p S) (mem a) x
theorem timedSplit (f : Act) (c p x z : Term) (b : Bool) (back : Next x c)
    (scan : Go (probe ⬝ Feedback.guard (output f true) (output f false) x)
     (Feedback.guard (output f true) (output f false) x)
      (if b then rho p S z else t z)) :
    ∃ y n, 12 ≤ n ∧ Pre n (cmd f ⬝ x) (output f b) y ∧
      Next y (if b then p else c) ∧ Via y x := by
  let U := output f true
  let V := output f false
  let G := Feedback.guard U V x
  have st : Pre 12 (cmd f ⬝ x) (probe) G := fun _ => ⟨_,rfl⟩
  cases b
  · let arg := H (K V x) z
    have d : Go (G ⬝ t z) U arg := ⟨11,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨j,g⟩ := RestoreLog.safe f x arg ((Preserve.hv _ _).chain (Preserve.kv _ _))
    have r : Go (arg ⬝ t j) V (H x j) := ⟨20,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨n,k⟩ := ((scan.thenGo d).thenGo g).thenGo r
    exact ⟨H x j,12+n,by omega,Preserve.timed st k,fun v => (ht x j v).thenGo (back v),Preserve.hv _ _⟩
  · let arg := s (K V x) ⬝ rho p S z
    have d : Go (G ⬝ rho p S z) U arg := ⟨13,fun _ => ⟨_,rfl⟩⟩
    have va : Via arg (K V x) :=
      ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,
       fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
    obtain ⟨n,k⟩ := scan.thenGo d
    exact ⟨arg,12+n,by omega,Preserve.timed st k,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩,va.chain (Preserve.kv _ _)⟩

def jump (q p : Term) (a : Bits) (b : Bool) := if checkBit a b then p else q
def write (f : Act) (a : Bits) (b : Bool) := (a++[b]) ++ (f (checkBit a b)).toList
theorem commit (f : Act) (h : Live q p (a++[b]) x) :
 ∃ z i, 12 ≤ i ∧ Pre i (cmd f ⬝ x) (jump q p a b) (t z) ∧
   Live (jump q p a b) p (write f a b) z := by
 obtain ⟨v,g⟩ := test (f:=f) h.2
 obtain ⟨y,n,b1,d,l1,r1⟩ := timedSplit f q p x v (checkBit a b) h.1 g
 obtain ⟨z,k,j,u⟩ := RestoreLog.emit f (checkBit a b)
    (show Go (output f (checkBit a b) ⬝ y) (output f (checkBit a b)) y from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left (jump q p a b) [] y from l1) (passR r1 h.2)
 obtain ⟨m,e⟩ := k.thenGo (j z)
 refine ⟨z,n+m,by omega,Preserve.timed d e,j,?_⟩
 rw [mem,write,RestoreLog.cat,List.append_assoc]; exact u

def flip : Act := fun c => some c
def engine := perm (cmd flip)
def Ready (a : Bits) (b : Bool) (x : Term) := Live engine engine (a++[b]) x
theorem tick (h : Ready a b x) :
 ∃ z i, 15 ≤ i ∧ Pre i (engine ⬝ t x) engine (t z) ∧ Ready (a++[b]) (checkBit a b) z := by
 have v : Live engine engine (a++[b]) (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
   passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 obtain ⟨z,i,g,d,r⟩ := commit flip v
 simp only [jump,ite_self] at d r
 exact ⟨z,3+i,by omega,Preserve.timed (show Pre 3 (engine ⬝ t x) (cmd flip) (relay x)
   from fun _ => ⟨_,rfl⟩) d,r⟩
#print axioms tick
def stage (x : Term) := cell (cmd flip) x
def build := op B [cmd flip]
theorem generate (h : Live q p (a++[b]) x) :
 ∃ z i, 46 ≤ i ∧ Pre i (build ⬝ x) (jump (stage x) p a b) (t z) ∧
   Live (jump (stage x) p a b) p ((a++[b])++[checkBit a b]) z := by
 let y := view x (d (stage x))
 have v : Via y x := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
 have k : Live (stage x) p (a++[b]) y := ⟨vd _ _, passR v h.2⟩
 obtain ⟨z,i,g,e,r⟩ := commit flip k
 exact ⟨z,34+i,by omega,Preserve.timed (show Pre 34 (build ⬝ x) (cmd flip) y from
   fun _ => ⟨_,rfl⟩) e,r⟩

theorem reenter (h : Live q p (a++[b]) x) (hn : checkBit a b = false) :
 ∃ z i, 61 ≤ i ∧ Pre i (build ⬝ x) (jump x p (a++[b]) false) (t z) ∧
   Live (jump x p (a++[b]) false) p (((a++[b])++[false])++[checkBit (a++[b]) false]) z := by
 obtain ⟨y,i,g,d,r⟩ := generate h
 simp only [jump,hn,Bool.false_eq_true,↓reduceIte] at d r
 have v : Live x p ((a++[b])++[false]) (view x (t y)) := ⟨vt _ _,passR (viewVia x y) r.2⟩
 obtain ⟨z,j,l,f,w⟩ := commit flip v
 have k : Pre 3 (stage x ⬝ t y) (cmd flip) (view x (t y)) := fun _ => ⟨_,rfl⟩
 exact ⟨z,i+(3+j),by omega,Preserve.timed d (Preserve.timed k f),w⟩
#print axioms reenter
def initial (b : Bool) : Bits := if b then [false] else [true,true]
def seed135 (a : Bits) := Routes60.seed engine (cap engine S) [] (mem a)
theorem level (a : Bits) (b : Bool) :
 RestoreLog.val (a++[b]) = change (RestoreLog.val a) b := by simp [RestoreLog.val,List.foldl_append]
theorem distinguish (h : RestoreLog.val (a++[b]) = 1) : checkBit a b = !b := by
 rw [checkBit,h]; cases b <;> rfl
theorem recurrent (b : Bool) (n : Nat) :
 ∃ a x i, 15*(2*n+1) ≤ i ∧ Pre i (seed135 (initial b)) engine (t x) ∧ Ready a b x ∧
 RestoreLog.val (a++[b]) = 1 ∧ checkBit a b = !b ∧
 ∃ j y, 15 ≤ j ∧ Pre j (engine ⬝ t x) engine (t y) ∧ Ready (a++[b]) (!b) y ∧
 RestoreLog.val ((a++[b])++[!b]) = (if b then 0 else 2) := by
 induction n with
 | zero =>
   let a : Bits := if b then [] else [true]
   have eq : initial b = a++[!b] := by cases b <;> rfl
   obtain ⟨x,g,k,r⟩ := start engine (cap engine S) [] (mem (a++[!b]))
   obtain ⟨i,e⟩ := g.thenGo (k x)
   obtain ⟨y,j,l,f,w⟩ := tick (show Ready a (!b) x from ⟨k,r⟩)
   have u : checkBit a (!b) = b := by cases b <;> rfl
   rw [u] at w
   obtain ⟨z,m,o1,d1,v⟩ := tick w
   have h : RestoreLog.val ((a++[!b])++[b]) = 1 := by cases b <;> rfl
   rw [distinguish h] at v
   unfold seed135
   rw [eq]
   exact ⟨_,y,i+j,by omega,Preserve.timed e f,w,h,distinguish h,m,z,o1,d1,v,by rw [level,h]; cases b <;> rfl⟩
 | succ n ih =>
   obtain ⟨a,x,i,l,e,_,_,_,j,y,m,d,v,h⟩ := ih
   obtain ⟨z,k,o1,g,w⟩ := tick v
   have eq : checkBit (a++[b]) (!b) = b := by rw [checkBit,h]; cases b <;> rfl
   rw [eq] at w
   have t1 : RestoreLog.val (((a++[b])++[!b])++[b]) = 1 := by rw [level,h]; cases b <;> rfl
   obtain ⟨u,n1,o2,d1,v1⟩ := tick w
   rw [distinguish t1] at v1
   exact ⟨_,z,i+j+k,by omega,Preserve.timed (Preserve.timed e d) g,w,t1,distinguish t1,n1,u,o2,d1,v1,by rw [level,t1]; cases b <;> rfl⟩
#print axioms recurrent
open Rank in
theorem pure (a : Bits) : Closed (seed135 a) ∧ Closed build := by
  let f := flip
  have clp : Closed P := cleanOp A (clOs _)
  have clg : Closed g0 := cleanOp C (by simp)
  have cmd : Closed (cmdW 1 true) := clp
  have w1 : Closed (wire (cost 1 true) [cmdW 1 true]) :=
    cleanOp B (by simp [mid,cmd])
  have w0 : Closed (wire 0 dec) := cleanOp B (by simp [mid,RestoreLog.dec,clg])
  have out (b : Bool) : Closed (output f b) := by
    unfold RestoreLog.output
    cases f b with
    | none =>
      cases b
      · exact cleanOp B (by simp)
      · exact clO
    | some j =>
      cases j
      · exact cleanOp A (by simp [Grove.payload,w0])
      · exact cleanOp A (by simp [Grove.payload,w1])
  have c1 : Closed probe := cleanOp B (by simp [clg])
  have c : Closed engine := by
    simp [engine,Reenter135.cmd,← show f = Reenter135.flip from rfl,Feedback.branch,perm,delta,rows,pack,install,Head45.w,f0,Closed,out,c1,T]
  have bc : Closed (cap engine S) := by
    simp [cap,d,s,t,Head45.w,Closed,c]
  have rec1 (b : Bool) : Clean (record b) := by
    cases b <;> simp [record,entry,w0,w1]
  have ls1 (l : Bits) : Clean (l.flatMap record) := by
    induction l <;> simp [*]
  have z (l : Wd) (h : Clean l) : Closed (cells l (cap engine S)) := by
    induction l with
    | nil => exact bc
    | cons g l ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have t1 := z (mem a) (by simp [mem,tape,ls1,clp])
  have cb : Closed (Reenter135.cmd f) := by simp [Reenter135.cmd,Feedback.branch,rows,pack,install,Head45.w,Closed,out,c1,T]
  refine ⟨?_, cleanOp B (by simp [show Closed (Reenter135.cmd Reenter135.flip) from cb])⟩
  simp [seed135,Routes60.seed,plain,t,o,f0,Closed,cells,c,t1]
def loop135 := perm build
def compiled (a : Bits) := Routes60.seed loop135 (cap loop135 S) [] (mem a)
theorem roundTrip (h : Live loop135 loop135 (a++[true]) x)
 (hn : RestoreLog.val (a++[true]) ≤ 2) :
 ∃ z i, 64 ≤ i ∧ Pre i (loop135 ⬝ t x) loop135 (t z) ∧
   Live loop135 loop135 (((a++[true])++[false])++[true]) z := by
 have v : Live loop135 loop135 (a++[true]) (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
   passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 obtain ⟨z,i,g,d,r⟩ := reenter v (by simp [checkBit,change])
 have eq : checkBit (a++[true]) false = true := by
   rw [checkBit,level]; simp [change]; omega
 simp only [jump,eq,↓reduceIte] at d r
 exact ⟨z,3+i,by omega,Preserve.timed (show Pre 3 (loop135 ⬝ t x) build (relay x)
   from fun _ => ⟨_,rfl⟩) d,r⟩
def trail (a : Bits) : Nat → Bits
 | 0 => a
 | n+1 => (trail a n ++ [true]) ++ [false]
theorem rebuilt (a : Bits) (hn : RestoreLog.val a ≤ 1) (n : Nat) :
 ∃ x i, 64*n ≤ i ∧ Pre i (compiled (a++[true])) loop135 (t x) ∧
 Live loop135 loop135 (trail a n ++ [true]) x := by
 induction n with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start loop135 (cap loop135 S) [] (mem (a++[true]))
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨x,i,by simp,e,k,r⟩
 | succ n ih =>
   obtain ⟨x,i,l,e,v⟩ := ih
   have same (j : Nat) : RestoreLog.val (trail a j) = RestoreLog.val a := by
     induction j with
     | zero => rfl
     | succ j ih => rw [trail,level,level,ih]; simp [change]
   obtain ⟨z,k,m,d,w⟩ := roundTrip v (by rw [level,same]; simp [change]; omega)
   exact ⟨z,i+k,by omega,Preserve.timed e d,w⟩

theorem decision (h : Live q p (a++[b]) x) (y : Term) :
 ∃ z i, 15 ≤ i ∧ Pre i (stage x ⬝ d y) (output flip (checkBit a b)) z ∧
 Next z (jump y p a b) ∧ Via z x := by
 have v : Via (view x (d y)) x := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
 obtain ⟨u,k⟩ := test (f:=flip) (a:=a) (b:=b) (passR v h.2)
 obtain ⟨z,i,g,e,j,r⟩ := timedSplit flip y p _ u (checkBit a b) (vd _ _) k
 exact ⟨z,3+i,by omega,Preserve.timed (show Pre 3 (stage x ⬝ d y) (cmd flip) (view x (d y))
   from fun _ => ⟨_,rfl⟩) e,j,r.chain v⟩
theorem different : output flip true ≠ output flip false := by intro h; cases h
#print axioms decision
#print axioms different
#print axioms pure
#print axioms rebuilt
theorem installed (x : Term) : Pre 31 (build ⬝ x) (stage x) (d (stage x)) :=
 fun _ => ⟨_,rfl⟩
theorem factor (a : Bits) (b : Bool) :
 checkBit a b = (!b && decide (RestoreLog.val (a++[b]) ≤ 1)) := by
 cases b <;> simp [checkBit,change,Nat.sub_eq_zero_iff_le]
#print axioms installed
#print axioms factor
open Rank in
theorem pureCompiled (a : Bits) : Closed (compiled a) := by
  have clp : Closed P := cleanOp A (clOs _)
  have clg : Closed g0 := cleanOp C (by simp)
  have cmd : Closed (cmdW 1 true) := clp
  have w1 : Closed (wire (cost 1 true) [cmdW 1 true]) := cleanOp B (by simp [mid,cmd])
  have w0 : Closed (wire 0 dec) := cleanOp B (by simp [mid,RestoreLog.dec,clg])
  have c : Closed loop135 := by simp [loop135,perm,delta,f0,Closed,(pure a).2]
  have bc : Closed (cap loop135 S) := by
    simp [cap,d,s,t,Head45.w,Closed,c]
  have rec1 (b : Bool) : Clean (record b) := by
    cases b <;> simp [record,entry,w0,w1]
  have ls1 (l : Bits) : Clean (l.flatMap record) := by
    induction l <;> simp [*]
  have z (l : Wd) (h : Clean l) : Closed (cells l (cap loop135 S)) := by
    induction l with
    | nil => exact bc
    | cons g l ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have t1 := z (mem a) (by simp [mem,tape,ls1,clp])
  simp [compiled,Routes60.seed,plain,t,o,f0,Closed,cells,c,t1]
#print axioms pureCompiled
end Reenter135
