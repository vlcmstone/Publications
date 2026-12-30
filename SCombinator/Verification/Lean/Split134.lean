import RestoreLog
namespace Split134
open Head45 Head45.Term Return47 Routes60 Dir Indexed Bank49 Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x : Term} {l r : Wd} {a : Bits} {f : Act}
def instr (f : Act) := Feedback.branch (loan 3) (output f true) (output f false)
def slot (f : Act) := cell (instr f)
def State (q p : Term) (a : Bits) (x : Term) :=
 Next x q ∧ Right (cap p S) (data a) x
-- Adapted from RestoreLog.read, with the right return free.
theorem test (h : Right (cap p S) (data a) x) :
    ∃ z, Go (loan 3 ⬝ Feedback.guard (output f true) (output f false) x) (Feedback.guard (output f true) (output f false) x)
      (if bit a then rho (p) S z else t z) := by
  let g := Feedback.guard (output f true) (output f false) x
  have b := passR (Feedback.via (output f true) (output f false) _) h
  have d0 : Stored g [] g := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
  have j := drain 3 (execOp (i:=B) (w:=ls 3) (show Go (loan 3 ⬝ g) (loan 3) g from
    ⟨0,fun _ => ⟨_,rfl⟩⟩) d0 b)
  have k := bo (fetchAll a (r:=[a0,P]) j)
  have e : Walk (loan 3 ⬝ g) g (cap p S) A (ls 3) (stock (val a)) := replayAll a 0 k
  unfold bit
  cases eq : val a with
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
    have ok : ∃ r, Walk (loan 3 ⬝ g) g (cap p S) A [] r := by
      cases n with
      | zero => exact ⟨_,bo (al (ao (takeB (i:=A) (w:=[a0]) e2)))⟩
      | succ n =>
        cases n with
        | zero => exact ⟨_,ao (takeB (i:=A) (w:=[a0]) (al (bo e2)))⟩
        | succ n => exact ⟨_,bo (al (bo e2))⟩
    obtain ⟨_,y,c,l1,_⟩ := ok
    exact ⟨y,c.thenGo (l1.normal y)⟩


theorem timedSplit (f : Act) (c p x z : Term) (b : Bool) (back : Next x c)
    (probe : Go (loan 3 ⬝ Feedback.guard (output f true) (output f false) x)
     (Feedback.guard (output f true) (output f false) x)
      (if b then rho p S z else t z)) :
    ∃ y n, 12 ≤ n ∧ Pre n (instr f ⬝ x) (output f b) y ∧
      Next y (if b then p else c) ∧ Via y x := by
  let U := output f true
  let V := output f false
  let G := Feedback.guard U V x
  have st : Pre 12 (instr f ⬝ x) (loan 3) G := fun _ => ⟨_,rfl⟩
  cases b
  · let arg := H (K V x) z
    have d : Go (G ⬝ t z) U arg := ⟨11,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨j,g⟩ := RestoreLog.safe f x arg ((Preserve.hv _ _).chain (Preserve.kv _ _))
    have r : Go (arg ⬝ t j) V (H x j) := ⟨20,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨n,k⟩ := ((probe.thenGo d).thenGo g).thenGo r
    exact ⟨H x j,12+n,by omega,Preserve.timed st k,fun v => (ht x j v).thenGo (back v),Preserve.hv _ _⟩
  · let arg := s (K V x) ⬝ rho p S z
    have d : Go (G ⬝ rho p S z) U arg := ⟨13,fun _ => ⟨_,rfl⟩⟩
    have va : Via arg (K V x) :=
      ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,
       fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
    obtain ⟨n,k⟩ := probe.thenGo d
    exact ⟨arg,12+n,by omega,Preserve.timed st k,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩,va.chain (Preserve.kv _ _)⟩

def dest (q p : Term) (a : Bits) := if bit a then p else q
theorem commit (f : Act) (h : State q p a x) :
 ∃ z i, 12 ≤ i ∧ Pre i (instr f ⬝ x) (dest q p a) (t z) ∧
   State (dest q p a) p (RestoreLog.next f a) z := by
 obtain ⟨v,g⟩ := test (f:=f) h.2
 obtain ⟨y,n,b,d,l1,r1⟩ := timedSplit f q p x v (bit a) h.1 g
 obtain ⟨z,k,j,u⟩ := RestoreLog.emit f (bit a)
    (show Go (output f (bit a) ⬝ y) (output f (bit a)) y from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left (dest q p a) [] y from l1) (passR r1 h.2)
 obtain ⟨m,e⟩ := k.thenGo (j z)
 refine ⟨z,n+m,by omega,Preserve.timed d e,j,?_⟩
 rw [data,RestoreLog.next,RestoreLog.cat,List.append_assoc]; exact u

theorem dispatch (f : Act) (h : Right (cap p S) (data a) x) (q : Term) :
 ∃ z i, 15 ≤ i ∧ Pre i (slot f q ⬝ t x) (dest q p a) (t z) ∧
   State (dest q p a) p (RestoreLog.next f a) z := by
 let y := view q (t x)
 have v : State q p a y := ⟨vt q x,passR (viewVia q x) h⟩
 obtain ⟨z,n,b,d,j⟩ := commit f v
 exact ⟨z,3+n,by omega,Preserve.timed (show Pre 3 (slot f q ⬝ t x) (instr f) y from
   fun _ => ⟨_,rfl⟩) d,j⟩

def stack (f : Act) : Nat → Term → Term
 | 0,q => q
 | n+1,q => slot f (stack f n q)
def bank (n : Nat) := pairCode 0 n
def debit (a : Bits) (i : Nat) := a ++ List.replicate i false
theorem runPair (q p : Term) (m n : Nat) {x : Term} (h : State (stack consume m q) p (bank n) x) :
 ∃ z i, 15 * min m n ≤ i ∧ Pre i (stack consume m q ⬝ t x)
    (if m ≤ n then q else p) (t z) ∧ State (if m ≤ n then q else p) p (pairCode (min m n) n) z := by
 suffices ∀ k j : Nat, k ≤ n → ∀ y, State (stack consume j q) p (pairCode k n) y →
    ∃ z i, 15 * min j (n-k) ≤ i ∧ Pre i (stack consume j q ⬝ t y)
    (if j ≤ n-k then q else p) (t z) ∧ State (if j ≤ n-k then q else p) p (pairCode (k+min j (n-k)) n) z by
   simpa using this 0 m (by omega) x h
 intro k j
 induction j generalizing k with
 | zero => intro _ y v; exact ⟨y,0,by simp,by simp; exact fun _ => ⟨_,rfl⟩,by simpa [stack] using v⟩
 | succ j ih =>
   intro b y v
   obtain ⟨w,i,g,d,back,r⟩ := dispatch consume v.2 (stack consume j q)
   by_cases e : k = n
   · subst k
     simp [dest,bit,amount] at d back
     simp [RestoreLog.next,consume,bit,amount] at r
     exact ⟨w,i,by simp,by simpa [stack] using d,by simp; exact ⟨back,r⟩⟩
   have ne : n-k ≠ 0 := by omega
   simp [dest,bit,amount,ne] at d back
   have rr : Right (cap p S) (data (pairCode (k+1) n)) w := by
     simp [RestoreLog.next,consume,bit,amount,ne] at r
     simpa [pairCode,List.replicate_succ',List.append_assoc] using r
   obtain ⟨z,l,u,a1,t1⟩ := ih (k+1) (by omega) w ⟨back,rr⟩
   have eq : (if j+1 ≤ n-k then q else p) = (if j ≤ n-(k+1) then q else p) := by split <;> split <;> first | rfl | omega
   rw [eq,show k+min (j+1) (n-k) = k+1+min j (n-(k+1)) by omega]
   exact ⟨z,i+l,by omega,Preserve.timed d a1,t1⟩
#print axioms runPair

-- One route holds an independent program. The other supplies a reset vector.
def raise : Act := fun _ => some true
def drive (f : Act) := perm (instr f)
def feed (f : Act) (a : Bits) : Nat → Bits
 | 0 => a
 | j+1 => RestoreLog.next f (feed f a j)
theorem cycle (f : Act) (h : State (drive f) p a x)
    (ok : bit a = true → p = drive f) :
 ∃ z i, 15 ≤ i ∧ Pre i (drive f ⬝ t x) (drive f) (t z) ∧
   State (drive f) p (RestoreLog.next f a) z := by
 have b : State (drive f) p a (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
   passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 obtain ⟨z,i,g,d,r⟩ := commit f b
 have eq : dest (drive f) p a = drive f := by unfold dest; split <;> first | rfl | apply ok; assumption
 rw [eq] at d r
 exact ⟨z,3+i,by omega,Preserve.timed (show Pre 3 (drive f ⬝ t x) (instr f) (relay x)
   from fun _ => ⟨_,rfl⟩) d,r⟩

-- A permanent left writer never consults the right reset address.
def pump := perm (output raise true)
def append (a : Bits) (j : Nat) := a ++ List.replicate j true
theorem grow (h : State pump p a x) :
 ∃ z i, 3 ≤ i ∧ Pre i (pump ⬝ t x) pump (t z) ∧ State pump p (a++[true]) z := by
 have b : State pump p a (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
   passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 obtain ⟨z,g,k,v⟩ := RestoreLog.emit raise true
   (show Go (output raise true ⬝ relay x) (output raise true) (relay x) from ⟨0,fun _ => ⟨_,rfl⟩⟩)
   (show Left pump [] (relay x) from b.1) b.2
 obtain ⟨i,e⟩ := g.thenGo (k z)
 refine ⟨z,3+i,by omega,Preserve.timed (show Pre 3 (pump ⬝ t x) (output raise true) (relay x)
   from fun _ => ⟨_,rfl⟩) e,k,?_⟩
 rw [data,RestoreLog.cat,List.append_assoc]; exact v

def flip : Act := fun b => some b
def reset := drive flip
def ctl (m n : Nat) := if m ≤ n then pump else reset
def input (m n : Nat) := Routes60.seed (stack consume m pump) (cap reset S) [] (data (bank n))
def records (m n j : Nat) :=
 if m ≤ n then append (pairCode m n) j else feed flip (pairCode n n) j
theorem autonomous (m n j : Nat) :
 ∃ i z, 15 * min m n + 3*j ≤ i ∧ Pre i (input m n) (ctl m n) (t z) ∧
   State (ctl m n) reset (records m n j) z := by
 induction j with
 | zero =>
   obtain ⟨x,g,b,c⟩ := start (stack consume m pump) (cap reset S) [] (data (bank n))
   obtain ⟨i,e⟩ := g.thenGo (b x)
   obtain ⟨z,k,h,d,r⟩ := runPair pump reset m n ⟨b,c⟩
   have eq : records m n 0 = pairCode (min m n) n := by
     by_cases v : m ≤ n
     · simp [records,v,append,Nat.min_eq_left v]
     · simp [records,v,feed,Nat.min_eq_right (by omega : n ≤ m)]
   rw [eq]
   exact ⟨i+k,z,by omega,Preserve.timed e d,r⟩
 | succ j ih =>
   obtain ⟨i,x,h,d,r⟩ := ih
   by_cases e : m ≤ n
   · simp only [ctl,records,e,↓reduceIte] at d r ⊢
     obtain ⟨z,k,b,f,l⟩ := grow r
     refine ⟨i+k,z,by omega,Preserve.timed d f,?_⟩
     simpa [append,List.replicate_succ',List.append_assoc] using l
   · simp only [ctl,records,e,↓reduceIte] at d r ⊢
     obtain ⟨z,k,b,f,l⟩ := cycle flip r (fun _ => rfl)
     exact ⟨i+k,z,by omega,Preserve.timed d f,l⟩

theorem effect (m n j : Nat) :
 RestoreLog.val (records m n j) = if m ≤ n then n-m+j else j%2 := by
 by_cases h : m ≤ n
 · have aux (k i : Nat) : (List.replicate k true).foldl change i = i+k := by
     induction k generalizing i <;> simp [List.replicate_succ,change, *] <;> omega
   simp only [records,h,↓reduceIte,append,RestoreLog.val,List.foldl_append,aux]
   exact congrArg (·+j) (amount m n)
 · simp only [records,h,↓reduceIte]
   induction j with
   | zero => simp [feed,amount]
   | succ j ih =>
     rw [feed,RestoreLog.factor,ih]
     by_cases g : j%2 = 0
     · simp [RestoreLog.update,flip,g,change]; omega
     · simp [RestoreLog.update,flip,g,change]; omega
#print axioms autonomous
#print axioms effect

-- Install an arbitrary new left program without copying it into the journal.
def reload (c : Term) := perm (install o [T,t (S ⬝ c)])
theorem load (c : Term) (h : Right (cap p S) (data a) x) :
 ∃ z, Pre 17 (reload c ⬝ t x) c (t z) ∧ State c p a z := by
 let y := plain c (relay x)
 have v : Via (relay x) x :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
 exact ⟨y,fun _ => ⟨_,rfl⟩,plainT _ _,passR ((plainVia c _).chain v) h⟩

def AtPC (src c p : Term) (a : Bits) (b : Nat) :=
 ∃ i x, b ≤ i ∧ Pre i src c (t x) ∧ State c p a x
variable {src : Term} {b : Nat}
theorem advance (r : AtPC src (slot f q) p a b) :
 AtPC src (dest q p a) p (RestoreLog.next f a) (b+15) := by
 obtain ⟨i,x,lo,g,h⟩ := r
 obtain ⟨z,k,hk,e,v⟩ := dispatch f h.2 q
 exact ⟨i+k,z,by omega,Preserve.timed g e,v⟩
theorem driveStep (r : AtPC src (drive f) p a b) :
 AtPC src (dest (drive f) p a) p (RestoreLog.next f a) (b+15) := by
 obtain ⟨i,x,lo,g,h⟩ := r
 have u : State (drive f) p a (relay x) :=
   ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 v),
   passR (show Via (relay x) x from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) h.2⟩
 obtain ⟨z,k,hk,e,v⟩ := commit f u
 have d : Pre 3 (drive f ⬝ t x) (instr f) (relay x) := fun _ => ⟨_,rfl⟩
 exact ⟨i+(3+k),z,by omega,Preserve.timed g (Preserve.timed d e),v⟩
def Value (src c p : Term) (n b : Nat) := ∃ a, RestoreLog.val a = n ∧ AtPC src c p a b
theorem up {m n} (r : Value src (stack raise (m+1) q) p (n+1) b) :
 Value src (stack raise m q) p (n+2) (b+15) := by
 obtain ⟨a,h,d⟩ := r
 have u := advance (f:=raise) (q:=stack raise m q) d
 refine ⟨RestoreLog.next raise a,?_,?_⟩
 · simp [RestoreLog.factor,RestoreLog.update,h,raise,change]
 · simpa [dest,bit,h] using u
theorem down {n} (r : Value src reset p (n+1) b) :
 Value src reset p n (b+15) := by
 obtain ⟨a,h,d⟩ := r
 have u := driveStep (f:=flip) d
 refine ⟨RestoreLog.next flip a,?_,?_⟩
 · simp [RestoreLog.factor,RestoreLog.update,h,flip,change]
 · simpa [dest,bit,h,reset] using u
theorem zero (r : Value src reset p 0 b) : Value src p p 1 (b+15) := by
 obtain ⟨a,h,d⟩ := r
 have u := driveStep (f:=flip) d
 refine ⟨RestoreLog.next flip a,?_,?_⟩
 · simp [RestoreLog.factor,RestoreLog.update,h,flip,change]
 · simpa [dest,bit,h] using u

def wheel (m : Nat) := reload (stack raise m reset)
def seed (m : Nat) := Routes60.seed reset (cap (wheel m) S) [] (data [])
theorem beginLap (m : Nat) (r : Value src reset (wheel m) 0 b) :
 Value src (stack raise m reset) (wheel m) 1 (b+32) := by
 obtain ⟨a,h,i,x,l,e,v⟩ := zero r
 obtain ⟨z,g,c⟩ := load (stack raise m reset) v.2
 exact ⟨a,h,i+17,z,by omega,Preserve.timed e g,c⟩
theorem rise (k m n : Nat) (r : Value src (stack raise (m+k) q) p (n+1) b) :
 Value src (stack raise m q) p (n+k+1) (b+15*k) := by
 induction k generalizing n b with
 | zero => simpa
 | succ k ih =>
   have h := ih (n+1) (up r)
   rw [show n+1+k+1 = n+k.succ+1 by omega, show b+15+15*k = b+15*k.succ by omega] at h
   exact h
theorem fall (k n : Nat) (r : Value src reset p (n+k) b) :
 Value src reset p n (b+15*k) := by
 induction k generalizing b with
 | zero => simpa
 | succ k ih =>
   have h := ih (down r)
   rw [show b+15+15*k = b+15*k.succ by omega] at h
   exact h
theorem repeatLap (m j : Nat) :
 Value (seed m) reset (wheel m) 0 ((47+30*m)*j) := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start reset (cap (wheel m) S) [] (data [])
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨[],rfl,i,x,by simp,e,k,r⟩
 | succ j ih =>
   have h := beginLap m ih
   rw [← Nat.zero_add m] at h
   have a := rise m 0 0 h
   have d := fall (m+1) 0 a
   rw [Nat.mul_succ]
   simp only [Nat.zero_add] at d
   rw [show (47+30*m)*j+(47+30*m)=(47+30*m)*j+32+15*m+15*(m+1) by omega]
   exact d
#print axioms repeatLap
#print axioms load
#print axioms up
#print axioms down
#print axioms zero

-- The two scratch representations of a unit are a replay record and an O response.
def tasks (k : Nat) := List.replicate k P
def coins (k : Nat) := List.replicate k true
theorem outbound (n k : Nat)
 (h : Walk u p q B (tasks k ++ l) (tape (coins n) ++ a0::r)) :
 Walk u p q B (tasks (k+n) ++ l) (a0::r) := by
 induction n generalizing k with
 | zero => exact h
 | succ n ih =>
   have eq : tape (coins (n+1)) = record true ++ tape (coins n) := by
     rw [coins,List.replicate_succ',RestoreLog.cat]; rfl
   rw [eq,List.append_assoc] at h
   rw [show k+n.succ = (k+1)+n by omega]
   exact ih (k+1) (one true h)
theorem inbound (n k : Nat)
 (h : Walk u p q A (tasks n ++ l) (Indexed.os k ++ r)) :
 Walk u p q A l (Indexed.os (k+n) ++ r) := by
 induction n generalizing k with
 | zero => exact h
 | succ n ih =>
   rw [show k+n.succ = (k+1)+n by omega]
   exact ih (k+1) (ao (takeA (i:=A) (w:=[a0]) h))
theorem exchange (n : Nat)
 (h : Walk u p q B l (tape (coins n) ++ a0::r)) :
 Walk u p q A (tasks n ++ l) r ∧ Walk u p q A l (Indexed.os n ++ r) := by
 have b := bo (outbound (l:=l) n 0 h)
 rw [Nat.zero_add] at b
 have c := inbound (r:=r) n 0 b
 rw [Nat.zero_add] at c
 exact ⟨b,c⟩
#print axioms exchange
open Rank in
theorem pureInstr (f : Act) : Closed (instr f) ∧ Closed (output f true) := by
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
  have c1 : Closed (loan 3) := cleanOp B (clLs _)

  exact ⟨by simp [instr,Feedback.branch,rows,pack,install,Head45.w,Closed,out,c1,T],out true⟩

theorem pureStack (f : Act) (m : Nat) (c : Term) (h : Closed c) : Closed (stack f m c) := by
 induction m with
 | zero => exact h
 | succ m ih => simp [stack,slot,cell,delta,t,Closed,ih,(pureInstr f).1]
theorem pureReset : Closed reset := by simp [reset,drive,perm,delta,f0,Closed,(pureInstr flip).1]
theorem pureWheel (m : Nat) : Closed (wheel m) := by
 have h := pureStack raise m reset pureReset
 simp [wheel,reload,perm,install,delta,f0,o,t,T,Closed,h]
theorem pureSeed (m : Nat) : Closed (seed m) := by
 have h := pureWheel m
 have aux : Closed (cap (wheel m) S) := by simp [cap,d,s,t,Head45.w,Closed,h]
 change Closed (o ⬝ plain reset (cell a0 (cell P (cap (wheel m) S))))
 have cp : Closed P := Rank.cleanOp A (Rank.clOs _)
 simp [plain,t,o,f0,Closed,cell,delta,pureReset,aux,cp,a0,op,cmd,make]


theorem pureInput (m n : Nat) : Closed (input m n) := by
 have hp : Closed pump := by simp [pump,perm,delta,f0,Closed,(pureInstr raise).2]
 have hc := pureStack consume m pump hp
 have base : Closed (RestoreLog.input flip (bank n)) := RestoreLog.closed _ _
 change Closed (o ⬝ plain reset (cells (data (bank n)) (cap reset S))) at base
 change Closed (o ⬝ plain (stack consume m pump) (cells (data (bank n)) (cap reset S)))
 exact ⟨base.1,⟨base.2.1.1,base.2.1.2.1,hc⟩,base.2.2⟩
theorem separation (n : Nat) :
 records n n 0 = records (n+1) n 0 ∧ ctl n n ≠ ctl (n+1) n ∧
 ∀ j, RestoreLog.val (records n n (j+2)) ≠ RestoreLog.val (records (n+1) n (j+2)) := by
 refine ⟨by simp [records,append,feed,show ¬ n+1 ≤ n by omega],?_,?_⟩
 · simp only [ctl,Nat.le_refl,↓reduceIte,Nat.not_succ_le_self]
   intro h
   cases h
 · intro j
   rw [effect,effect]
   simp
   omega
#print axioms separation
#print axioms pureSeed
#print axioms pureInput
end Split134
