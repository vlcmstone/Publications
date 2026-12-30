import Rewind144
namespace Sweep145
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog Stack143
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {u p q x y h : Term} {l r : Wd} {a b c : Bits} {v : List Op} {n i : Nat}
def drive := perm (install b0 (rows (pen Op.inspect)))
def guard (x : Term) := K (pen Op.inspect) (relay x)
def address (i : Nat) := archive (List.replicate i Op.inspect)
def live (q : Term) (r : Wd) (x : Term) := Next x drive ∧ Right q r x
theorem beginRead (e : live q r x) :
 Pre 34 (drive ⬝ t x) (guard x) (d (guard x)) ∧ Walk (guard x ⬝ d (guard x)) (guard x) q B [] r := by
 have b : Via (relay x) x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
   fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
 exact ⟨fun _ => ⟨_,rfl⟩,guard x,⟨0,fun _ => ⟨_,rfl⟩⟩,
   ⟨fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨0,fun _ => ⟨_,rfl⟩⟩⟩,passR ((Preserve.kv _ _).chain b) e.2⟩
def asks (i : Nat) := Stack143.prog (List.replicate i Op.inspect)
theorem more (e : live q (address i ++ r) x) (z : Term) :
 ∃ y, Go (guard x ⬝ t z) drive (t y) ∧ live q (address (i+1) ++ r) y := by
 let j := H (relay x) z
 have a : Go (guard x ⬝ t z) (pen Op.inspect) j := ⟨11,fun _ => ⟨_,rfl⟩⟩
 have k : Next j drive := fun i => ((ht _ _ i).thenGo
    (show Go (relay x ⬝ t i) x (t i) from ⟨11,fun _ => ⟨_,rfl⟩⟩)).thenGo (e.1 i)
 have b : Via (relay x) x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
   fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
 obtain ⟨y,g,f,v⟩ := Wire.write (mirrorOp Op.inspect) (payOp Op.inspect) a
   (show Left drive [] j from k) (passR ((Preserve.hv _ _).chain b) e.2)
 refine ⟨y,g.thenGo (f y),f,?_⟩
 rw [address,List.replicate_succ',archive,List.reverse_append,List.flatMap_append,List.append_assoc]
 exact v
def page (v : List Op) := archive v ++ [a0,b0]
def init (v : List Op) := archive v ++ [a0]
theorem load (g : Run v [] a) (f : Walk u p q B l (init v ++ r)) :
 Walk u p q A l (pile a ++ r) := by
 rw [init,List.append_assoc] at f
 exact execute g (bo (Stack143.fetchAll v (r:=a0::r) f))
theorem succ (i : Nat) : asks (i+1) = g0::b0::asks i := by
 rw [asks,List.replicate_succ,Stack143.prog,List.flatMap_cons]; rfl
theorem falseStep (f : Walk u p q A (g0::b0::l) (pile (false::a) ++ r)) :
 Walk u p q A l (pile a ++ r) := bo (al (Inject143.skip f))
theorem trueStep (b : Bool) (f : Walk u p q A (g0::b0::l) (pile (true::b::a) ++ r)) :
 Walk u p q A l (pile a ++ r) := by
 rw [pile,List.flatMap_cons,List.flatMap_cons,List.append_assoc,List.append_assoc] at f
 exact Stack143.drop b (Stack143.check true f)
theorem boundary0 (f : Walk u p q A (g0::b0::l) (b0::r)) :
 Walk u p q B (b0::l) r := bl (see (i:=B) (w:=[]) (takeA (i:=C) (w:=[]) f))
theorem boundary1 (f : Walk u p q A (g0::b0::l) (pile [true] ++ b0::r)) :
 Walk u p q B l r := bl (al (Stack143.check true f))
#print axioms more
def flag (b : Bool) : Wd := if b then [b0] else []
structure Path (r : Wd) (n : Nat) (b : Bool) : Prop where
 miss : ∀ {i u p q s}, i < n → Walk u p q B (asks i) (r ++ s) → ∃ z, Go u p (t z)
 pass : ∀ {u p q l s}, Walk u p q B (asks n ++ l) (r ++ s) → Walk u p q B (flag b ++ l) s
inductive Parse : Bits → Nat → Bool → Prop where
 | end0 : Parse [] 1 true
 | end1 : Parse [true] 1 false
 | zero {a : Bits} {n : Nat} {b : Bool} : Parse a n b → Parse (false::a) (n+1) b
 | one {a : Bits} {n : Nat} {b : Bool} (d : Bool) : Parse a n b → Parse (true::d::a) (n+1) b
variable {f j : Bool}
theorem finish (h : Walk u p q A [] r) : ∃ z, Go u p (t z) := by
 obtain ⟨z,k,d,_⟩ := h
 exact ⟨z,k.thenGo (d.normal _)⟩
theorem advance (e : Parse a n f) (h : Walk u p q A (asks n ++ l) (pile a ++ b0::r)) :
 Walk u p q B (flag f ++ l) r := by
 induction e with
 | end0 => exact boundary0 h
 | end1 => exact boundary1 h
 | zero _ ih => rw [succ] at h; exact ih (falseStep h)
 | one d _ ih => rw [succ] at h; exact ih (trueStep d h)
theorem short (e : Parse a n f) (hi : i < n) (h : Walk u p q A (asks i) (pile a ++ b0::r)) :
 ∃ z, Go u p (t z) := by
 induction e generalizing i with
 | end0 => have : i = 0 := by omega
           subst i; exact finish h
 | end1 => have : i = 0 := by omega
           subst i; exact finish h
 | zero _ ih =>
   cases i with
   | zero => exact finish h
   | succ i => rw [succ] at h; exact ih (by omega) (falseStep h)
 | one d _ ih =>
   cases i with
   | zero => exact finish h
   | succ i => rw [succ] at h; exact ih (by omega) (trueStep d h)
theorem pageRead (g : Run v [] a) (e : Parse a n f) : Path (page v) n f := by
 constructor
 · intro i u p q s hi k
   exact short e hi (load (r:=b0::s) g (by simpa [init,page] using k))
 · intro u p q l s k
   exact advance e (load (r:=b0::s) g (by simpa [init,page] using k))
theorem nextRead (g : Run v [] a) (k : Walk u p q B (flag j ++ l) (page v ++ r))
 (hp : j = true → a ≠ []) : Walk u p q A l (pile (a.drop j.toNat) ++ b0::r) := by
 have b := load (r:=b0::r) g (l:=flag j ++ l) (u:=u) (p:=p) (q:=q) (by simpa [init,page] using k)
 cases j with
 | false => exact b
 | true =>
   cases a with
   | nil => exact False.elim (hp rfl rfl)
   | cons d a =>
     rw [pile,List.flatMap_cons,List.append_assoc] at b
     exact Stack143.drop d b
theorem join (h : Path r i j) (g : Run v [] a) (hp : j = true → a ≠ [])
 (e : Parse (a.drop j.toNat) n f) : Path (r ++ page v) (i+n) f := by
 have cat (m : Nat) : asks (i+m) = asks i ++ asks m := by
   have e : List.replicate (i+m) Op.inspect = List.replicate i Op.inspect ++ List.replicate m Op.inspect := by
     clear h; induction i with
     | zero => simp
     | succ i ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
   rw [asks,Stack143.prog,e,List.flatMap_append]; rfl
 constructor
 · intro k u p q s hi b
   rw [List.append_assoc] at b
   by_cases le : k < i
   · exact h.miss le b
   rw [show k = i+(k-i) by omega,cat] at b
   exact short e (by omega) (nextRead g (h.pass b) hp)
 · intro u p q l s b
   rw [List.append_assoc,cat,List.append_assoc] at b
   exact advance e (nextRead g (h.pass b) hp)
#print axioms pageRead
#print axioms join
theorem readAt (e : live q (address i ++ r) x) :
 Walk (guard x ⬝ d (guard x)) (guard x) q B (asks i) r := by
 have b := Stack143.fetchAll (List.replicate i Op.inspect) (l:=[]) (r:=r) (beginRead e).2
 rw [List.append_nil] at b
 exact b
theorem grow (h : Path r n f) (s : Wd) (e : live q (r++s) x) (hi : i ≤ n) :
 ∃ z k, 34*i ≤ k ∧ Pre k (drive ⬝ t x) drive (t z) ∧ live q (address i ++ (r++s)) z := by
 induction i with
 | zero => exact ⟨x,0,by simp,fun xs => ⟨xs,rfl⟩,e⟩
 | succ i ih =>
   obtain ⟨z,k,l,b,c⟩ := ih (by omega)
   obtain ⟨y,g⟩ := h.miss (i:=i) (by omega) (readAt c)
   obtain ⟨u0,v0,j0⟩ := more c y
   obtain ⟨m,d⟩ := g.thenGo v0
   exact ⟨u0,k+(34+m),by omega,Preserve.timed b (Preserve.timed (beginRead c).1 d),j0⟩
def atEnd (r : Wd) (n : Nat) (s : Wd) (q x : Term) := live q (address n ++ (r++s)) x
theorem lastStep (h : Path r n f) (e : atEnd r n l q x) :
 Walk (guard x ⬝ d (guard x)) (guard x) q B (flag f) l := by
 have b := h.pass (l:=[]) (s:=l) (u:=guard x ⬝ d (guard x)) (p:=guard x) (q:=q)
   (by rw [List.append_nil]; exact readAt e)
 rw [List.append_nil] at b
 exact b
theorem hit (k : Path r n true) (e : live q (r++a0::h::l) x) :
 ∃ z y m, 34*(n+1) ≤ m ∧ Pre m (drive ⬝ t x) h y ∧ atEnd r n (a0::h::l) q z ∧
 Next y (guard z) ∧ Right q l y := by
 obtain ⟨z,i,b,d0,s0⟩ := grow k _ e (Nat.le_refl n)
 obtain ⟨w,c,f,tail,a,rest⟩ := al (bo (lastStep k s0))
 let y := view tail (d w)
 have u : Go (cell h tail ⬝ d w) h y := ⟨3,fun _ => ⟨_,rfl⟩⟩
 obtain ⟨j,r1⟩ := (c.thenGo (a.rd w)).thenGo u
 have via : Via y tail := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
 exact ⟨z,y,i+(34+j),by omega,Preserve.timed d0 (Preserve.timed (beginRead s0).1 r1),s0,
    fun v => (vd tail w v).thenGo (f.normal v),passR via rest⟩
theorem miss (k : Path r n false) (e : live q (r++a0::h::l) x) :
 ∃ z m, 34*(n+1) ≤ m ∧ Pre m (drive ⬝ t x) drive (t z) ∧ atEnd r (n+1) (a0::h::l) q z := by
 obtain ⟨y,i,b,d0,s0⟩ := grow k _ e (Nat.le_refl n)
 obtain ⟨w,g⟩ := finish (bo (lastStep k s0))
 obtain ⟨z,f,l1⟩ := more s0 w
 obtain ⟨j,s1⟩ := g.thenGo f
 exact ⟨z,i+(34+j),by omega,Preserve.timed d0 (Preserve.timed (beginRead s0).1 s1),l1⟩
#print axioms grow
#print axioms hit
#print axioms miss
theorem goRight (k : Path r n true) (b : live q (r++[a0,g0]) x) :
 ∃ z m, 34*(n+1) ≤ m ∧ Pre m (drive ⬝ t x) q (e z) := by
 obtain ⟨y,z,m,l,d0,_,_,a⟩ := hit k b
 obtain ⟨j,f⟩ := (show Via z q from a).re z
 exact ⟨z,m+(22+j),by omega,Preserve.timed d0 (Preserve.timed
   (show Pre 22 (g0 ⬝ z) z (e z) from fun _ => ⟨_,rfl⟩) f)⟩
theorem loopC (a : Right q [g0] x) :
 ∃ y m, 25 ≤ m ∧ Pre m (x ⬝ e x) y (e y) ∧ Right q [g0] y := by
 obtain ⟨z,g,b⟩ := a
 obtain ⟨j,f⟩ := g.re x
 let y := view z (e x)
 have v : Via y x := ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
 exact ⟨y,j+25,by omega,Preserve.timed f (show Pre 25 (cell g0 z ⬝ e x) y (e y) from
   fun _ => ⟨_,rfl⟩),passR v (show Right q [g0] x from ⟨z,g,b⟩)⟩
theorem trap (k : Path r n false) (b : live q (r++[a0,g0]) x) :
 ∃ y m, 34*(n+2) ≤ m ∧ Pre m (drive ⬝ t x) y (e y) ∧ Right q [g0] y := by
 obtain ⟨z,i,s0,c,h0⟩ := miss k b
 have cat (m : Nat) : asks (n+m) = asks n ++ asks m := by
   have e0 : List.replicate (n+m) Op.inspect = List.replicate n Op.inspect ++ List.replicate m Op.inspect := by
     clear k s0 h0; induction n with
     | zero => simp
     | succ n ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
   rw [asks,Stack143.prog,e0,List.flatMap_append]; rfl
 have a := readAt h0
 rw [cat] at a
 have j := k.pass a
 obtain ⟨y,⟨m,g⟩,_,u⟩ := takeA (i:=C) (w:=[]) (l:=[b0]) (bo j)
 exact ⟨y,i+(34+m),by omega,Preserve.timed c (Preserve.timed (beginRead h0).1 g),u⟩
#print axioms goRight
#print axioms trap
def seed0 (r : Wd) (q : Term) := Routes60.seed drive q [] (r++[a0,g0])
theorem boot (r : Wd) (q : Term) :
 ∃ z, Go (seed0 r q) drive (t z) ∧ live q (r++[a0,g0]) z := by
 obtain ⟨z,g,b,h⟩ := start drive q [] (r++[a0,g0])
 exact ⟨z,g.thenGo (b z),b,h⟩
theorem forever (k : Path r n false) (q : Term) (i : Nat) :
 ∃ y m, 25*i ≤ m ∧ Pre m (seed0 r q) y (e y) ∧ Right q [g0] y := by
 induction i with
 | zero =>
   obtain ⟨z,⟨l,b⟩,s⟩ := boot r q
   obtain ⟨y,m,_,d,h⟩ := trap k s
   exact ⟨y,l+m,by omega,Preserve.timed b d,h⟩
 | succ i ih =>
   obtain ⟨x,l,b,d,h⟩ := ih
   obtain ⟨y,m,c,g,s⟩ := loopC h
   exact ⟨y,l+m,by omega,Preserve.timed d g,s⟩
def calls (u : Term) := ∃ i l, run i (spine u []) = some (atom 0,l)
theorem exactCall (k : Path r n j) : calls (seed0 r (atom 0)) ↔ j = true := by
 cases j with
 | true =>
   obtain ⟨z,⟨l,b⟩,s⟩ := boot r (atom 0)
   obtain ⟨y,m,_,d⟩ := goRight k s
   obtain ⟨xs,f⟩ := Preserve.timed b d []
   exact iff_of_true ⟨l+m,e y::xs,f⟩ rfl
 | false =>
   refine ⟨?_,by simp⟩
   rintro ⟨i,l,h⟩
   obtain ⟨y,m,b,g,_⟩ := forever k (atom 0) (i+1)
   obtain ⟨xs,f⟩ := g []
   rw [show m=i+((m-i-1)+1) by omega,seq,h] at f
   simp [Head45.run] at f
#print axioms exactCall
end Sweep145
namespace Seal145
open Head45 Head45.Term Return47
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
def mark := S ⬝ S ⬝ S ⬝ S
def close : Term → Term
 | S => S
 | atom _ => mark
 | ap f g => ap (close f) (close g)
inductive Ok : Term → Prop where
 | leaf : Ok S
 | hole : Ok (atom 0)
 | applied : Ok (atom 0 ⬝ S ⬝ S)
 | one : Ok (S ⬝ S)
 | two {f : Term} : Ok f → Ok (S ⬝ f ⬝ S)
 | app {f g : Term} : Ok f → Ok g → g ≠ S → Ok (f ⬝ g)
abbrev St := Term × List Term
def valid (v : St) :=
 (v.1 = S ∨ v.1 = atom 0) ∧ (∀ t ∈ v.2, Ok t) ∧ (∀ t ∈ v.2.drop 2, t ≠ S)
def tail (l : List Term) := ∀ t ∈ l, Ok t ∧ t ≠ S
theorem init {u : Term} (h : Ok u) (l : List Term) (b : tail l) : valid (spine u l) := by
 have o (t) (e : t ∈ l) := (b t e).1
 have n (t) (e : t ∈ l) := (b t e).2
 induction h generalizing l with
 | leaf => exact ⟨Or.inl rfl,o,fun t e => n t (List.mem_of_mem_drop e)⟩
 | hole => exact ⟨Or.inr rfl,o,fun t e => n t (List.mem_of_mem_drop e)⟩
 | applied =>
   refine ⟨Or.inr rfl,?_,n⟩
   simp only [spine,List.forall_mem_cons]
   exact ⟨.leaf,.leaf,o⟩
 | one =>
   refine ⟨Or.inl rfl,?_,?_⟩
   · simpa [spine,Ok.leaf] using (show Ok S ∧ ∀ t ∈ l, Ok t from ⟨.leaf,o⟩)
   · exact fun t e => n t (List.mem_of_mem_drop (show t ∈ l.drop 1 from e))
 | two k =>
   refine ⟨Or.inl rfl,?_,n⟩
   simp only [spine,List.forall_mem_cons]
   exact ⟨k,.leaf,o⟩
 | @app _ y f g ne ih _ =>
   have c : tail (y :: l) := by
     simp only [tail,List.forall_mem_cons]
     exact ⟨⟨g,ne⟩,b⟩
   exact ih _ c (fun t e => (c t e).1) (fun t e => (c t e).2)
def expand (v : St) := spine (close v.1) (v.2.map close)
theorem unfoldSp (x : Term) (l : List Term) :
 expand (spine x l) = spine (close x) (l.map close) := by
 induction x generalizing l with
 | ap f g ih _ => exact ih (g::l)
 | _ => rfl
theorem lift {v w : St} {n : Nat} (h : valid v) (e : Head45.run n v = some w) :
 valid w ∧ Head45.run n (expand v) = some (expand w) := by
 induction n generalizing v with
 | zero => simp [Head45.run] at e; subst v; exact ⟨h,rfl⟩
 | succ n ih =>
   rcases v with ⟨z,l⟩
   obtain ⟨b,o,r⟩ := h
   change z = S ∨ z = atom 0 at b
   rcases b with rfl|rfl
   · match l with
     | [] | [_] | [_,_] => simp [Head45.run] at e
     | f::g::x::xs =>
       simp only [List.forall_mem_cons] at o
       change ∀ t ∈ x::xs, t ≠ S at r
       simp only [List.forall_mem_cons] at r
       have t : tail (x::(g ⬝ x)::xs) := by
         simp only [tail,List.forall_mem_cons]
         exact ⟨⟨o.2.2.1,r.1⟩,⟨.app o.2.1 o.2.2.1 r.1,by simp⟩,fun i a => ⟨o.2.2.2 i a,r.2 i a⟩⟩
       obtain ⟨a,j⟩ := ih (init o.1 _ t) e
       rw [unfoldSp] at j
       exact ⟨a,j⟩
   · simp [Head45.run] at e
#print axioms lift
theorem pure (u : Term) : Closed (close u) := by
 induction u <;> simp [close,Closed,mark, *]
inductive Q | leaf | one | two | yes | dead
def join : Q → Q → Q
 | .yes,_ => .yes
 | .leaf,.leaf => .one
 | .one,.leaf => .two
 | .two,.leaf => .yes
 | _,_ => .dead
def evalT : Term → Q
 | S => .leaf
 | atom _ => .dead
 | ap f g => join (evalT f) (evalT g)
def read (s : St) := s.2.foldl (fun a b => join a (evalT b)) (evalT s.1)
def detects (u : Term) := ∃ i v, Head45.run i (spine u []) = some v ∧ read v = .yes
theorem tree (t : Term) (xs : List Term) :
 read (spine t xs) = evalT (xs.foldl ap t) := by
 have general (v : Term) (l : List Term) :
     evalT (l.foldl ap v) = l.foldl (fun a b => join a (evalT b)) (evalT v) := by
   induction l generalizing v with
   | nil => rfl
   | cons a l ih => exact ih (v ⬝ a)
 induction t generalizing xs with
 | ap f g ih _ => exact ih (g::xs)
 | _ => exact (general _ _).symm
theorem dead (l : List Term) :
 l.foldl (fun a b => join a (evalT b)) Q.dead = Q.dead := by
 induction l with
 | nil => rfl
 | cons a l ih => exact ih
theorem yes (l : List Term) :
 l.foldl (fun a b => join a (evalT b)) Q.yes = Q.yes := by
 induction l with
 | nil => rfl
 | cons a l ih => exact ih
theorem reject {l : List Term} (v : valid (S,l)) : read (expand (S,l)) ≠ .yes := by
 have letter (x : Term) (h : x ≠ S) : evalT (close x) ≠ .leaf := by
   cases x with
   | S => exact False.elim (h rfl)
   | atom i => change Q.yes ≠ Q.leaf; simp
   | ap a b =>
     change join (evalT (close a)) (evalT (close b)) ≠ .leaf
     cases evalT (close a) <;> cases evalT (close b) <;> simp [join]
 change (l.map close).foldl (fun a b => join a (evalT b)) Q.leaf ≠ .yes
 match l with
 | [] => simp
 | [a] => cases e : evalT (close a) <;> simp [e,join]
 | [a,b] => cases e : evalT (close a) <;> cases f : evalT (close b) <;> simp [e,f,join]
 | a::b::c::l =>
   have k := letter c (v.2.2 c (by simp))
   have z (y : Q) (h : y ≠ .yes) : join y (evalT (close c)) = .dead := by
     cases y <;> cases e : evalT (close c) <;> simp_all [join]
   have b1 : join (join Q.leaf (evalT (close a))) (evalT (close b)) ≠ .yes := by
     cases evalT (close a) <;> cases evalT (close b) <;> simp [join]
   simp only [List.map_cons,List.foldl_cons,z _ b1,dead]
   simp
#print axioms reject
theorem sealing {u : Term} (ok : Ok u) : detects (close u) ↔ Sweep145.calls u := by
 have b := init ok [] (by simp [tail])
 constructor
 · rintro ⟨i,w,g,f⟩
   apply Classical.byContradiction; intro no
   have live (j : Nat) (hj : j ≤ i) : ∃ l, Head45.run j (spine u []) = some (S,l) := by
     induction j with
     | zero =>
       rcases h : spine u [] with ⟨a,l⟩
       rw [h] at b
       rcases b.1 with h1|h1
       · exact ⟨l,by rw [Head45.run,show a = S from h1]⟩
       · exact False.elim (no ⟨0,l,by rw [Head45.run,h,show a = atom 0 from h1]⟩)
     | succ j ih =>
       obtain ⟨l,e⟩ := ih (by omega)
       obtain ⟨v,k⟩ := lift b e
       rw [unfoldSp,List.map_nil] at k
       have t : 1 ≤ i-j := by omega
       rw [show i=j+((i-j-1)+1) by omega,seq,k] at g
       match l with
       | [] | [_] | [_,_] => simp [expand,close,spine,Head45.run] at g
       | a::b1::c::l =>
         have r : Head45.run (j+1) (spine u []) = some (spine a (c::(b1 ⬝ c)::l)) := by
           rw [seq,e]; rfl
         obtain ⟨z,_⟩ := lift b r
         rcases h : spine a (c::(b1 ⬝ c)::l) with ⟨a1,l1⟩
         rw [h] at r z
         rcases z.1 with h1|h1
         · exact ⟨l1,by rw [r,show a1 = S from h1]⟩
         · exact False.elim (no ⟨j+1,l1,by rw [r,show a1 = atom 0 from h1]⟩)
   obtain ⟨l,e⟩ := live i (Nat.le_refl i)
   obtain ⟨v,k⟩ := lift b e
   rw [unfoldSp,List.map_nil] at k
   rw [g] at k
   exact reject v ((Option.some.inj k) ▸ f)
 · rintro ⟨i,l,e⟩
   obtain ⟨_,k⟩ := lift b e
   rw [unfoldSp,List.map_nil] at k
   exact ⟨i,_,k,yes _⟩
#print axioms sealing
open Routes60 Dir Bank49 Indexed Grove Stack143 Sweep145
theorem single {x : Term} (h : Ok x) : Ok (S ⬝ x) := by
 cases x with
 | S => exact .one
 | _ => exact .app .leaf h (by simp)
theorem pair {x y : Term} (a : Ok x) (b : Ok y) : Ok (S ⬝ x ⬝ y) := by
 cases y with
 | S => exact .two a
 | _ => exact .app (single a) b (by simp)
def clean (l : Wd) := ∀ x ∈ l, Ok x
@[simp] theorem cons {x : Term} {l : Wd} : clean (x::l) ↔ Ok x ∧ clean l := by simp [clean]
@[simp] theorem cat {r l : Wd} : clean (r++l) ↔ clean r ∧ clean l := by simp [clean]; grind
@[simp] theorem nil : clean [] := by simp [clean]
theorem inst {k : Term} {l : Wd} (a : Ok k) (b : clean l) : Ok (install k l) := by
 induction l with
 | nil => exact a
 | cons _ l ih => exact pair (single (ih (cons.mp b).2)) (cons.mp b).1
theorem cellsOK {k : Term} {l : Wd} (a : Ok k) (b : clean l) : Ok (cells l k) := by
 induction l with
 | nil => exact a
 | cons _ l ih =>
   exact pair (single (single (cons.mp b).1)) (pair .leaf (single (ih (cons.mp b).2)))
theorem makeOK {k : Term} {l : Wd} (a : Ok k) (b : clean l) : Ok (make l k) := by
 induction l generalizing k with
 | nil => exact a
 | cons x l ih =>
   rw [make]
   apply ih _ (cons.mp b).2
   exact inst a (cons.mpr ⟨.leaf,cons.mpr ⟨.one,cons.mpr ⟨single (single (single (cons.mp b).1)),nil⟩⟩⟩)
@[simp] theorem oo : Ok o := pair (.two .leaf) .one
theorem opOK {l : Wd} (i : Dir) (b : clean l) : Ok (op i l) := by
 apply makeOK _ b
 cases i with
 | A => exact oo
 | B => exact inst (pair (.two .one) .leaf) (cons.mpr ⟨single (single .one),nil⟩)
 | C => exact inst (pair (.two .one) .leaf) (cons.mpr ⟨single (.two .leaf),nil⟩)
@[simp] theorem bb : Ok b0 := opOK B nil
@[simp] theorem gg : Ok g0 := opOK C nil
@[simp] theorem aa : Ok a0 := oo
@[simp] theorem L (n : Nat) : clean (ls n) := by induction n <;> simp [ls,List.replicate_succ,clean,bb] at *
@[simp] theorem O (n : Nat) : clean (Indexed.os n) := by induction n <;> simp [Indexed.os,List.replicate_succ,clean,aa] at *
theorem codeOK (i : Op) : clean (Stack143.code i) := by
 have b : Ok token := opOK A (by simp [Inject143.body])
 have c : Ok write1 := opOK A (by simp [b])
 have f : Ok RestoreLog.P := opOK A (O 1)
 match i with
 | Op.put true => simp [Stack143.code,c]
 | Op.put false => simp [Stack143.code,f]
 | Op.remove => simp [Stack143.code]
 | Op.inspect => simp [Stack143.code]
@[simp] theorem wf (i : Op) : Ok (wire (Stack143.width i) (Stack143.code i)) :=
 opOK B (by simp [mid,codeOK])
theorem safeDrive : Ok Sweep145.drive := by
 have a : Ok (pen Op.inspect) := opOK A (by simp [Grove.payload])
 have b : Ok (install b0 (rows (pen Op.inspect))) := inst bb (by
   rw [rows]
   exact cons.mpr ⟨.one,cons.mpr ⟨.leaf,cons.mpr ⟨pair (single .one) (single (single a)),nil⟩⟩⟩)
 exact pair (single (single b)) (.two .leaf)
theorem seedOK {r : Wd} (c : clean r) : Ok (seed0 r (atom 0)) := by
 have b : Ok (cells (r++[a0,g0]) (atom 0)) := cellsOK .hole (by simp [c])
 exact .app oo (.app (pair .leaf (single safeDrive)) (pair .leaf b) (by simp [t])) (by simp [plain,t])
theorem pageOK (v : List Op) : clean (page v) := by
 have a (l : List Op) : clean (l.flatMap doc) := by induction l <;> simp [doc, *]
 simp [page,archive,a]
def input (r : Wd) := close (seed0 r (atom 0))
theorem native {r : Wd} {n : Nat} {b : Bool} (k : Path r n b) (h : clean r) :
 Closed (input r) ∧ (detects (input r) ↔ b = true) :=
 ⟨pure _,(sealing (seedOK h)).trans (exactCall k)⟩
#print axioms native
end Seal145
namespace Tests145
open Head45 Head45.Term Return47 Routes60 Indexed Stack143 Sweep145 Seal145
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
def rep (b : Bool) (n : Nat) := List.replicate n b
theorem add (b : Bool) (m n : Nat) : rep b (m+n) = rep b m ++ rep b n := by
 induction m with
 | zero => simp [rep]
 | succ m ih => rw [Nat.succ_add]; exact congrArg (List.cons b) ih
def test (m n : Nat) :=
 build (rep false (2*m) ++ rep true (2*n+1)) ++ deletes (2*n)
theorem execute (m n : Nat) :
 Run (test m n) [] (rep false (2*(m-n)) ++ rep true (2*min m n+1)) := by
 unfold test
 apply Stack143.cat (buildRun _)
 by_cases h : m ≤ n
 · rw [Nat.sub_eq_zero_of_le h,Nat.min_eq_left h,
       show 2*n+1 = 2*(n-m)+(2*m+1) by omega,add true,← List.append_assoc]
   have d := removeMany (rep false (2*m) ++ rep true (2*(n-m))) (rep true (2*m+1))
   rw [show (rep false (2*m) ++ rep true (2*(n-m))).length = 2*n by simp [rep]; omega] at d
   exact d
 · rw [Nat.min_eq_right (by omega : n ≤ m),show 2*m = 2*n + 2*(m-n) by omega,
       add false,List.append_assoc]
   have d := removeMany (rep false (2*n)) (rep false (2*(m-n)) ++ rep true (2*n+1))
   rw [show (rep false (2*n)).length = 2*n by simp [rep]] at d
   exact d
theorem even (m : Nat) : Parse (rep true (2*m)) (m+1) true := by
 induction m with
 | zero => exact .end0
 | succ m ih => rw [Nat.mul_succ]; exact .one true ih
theorem odd (m : Nat) : Parse (rep true (2*m+1)) (m+1) false := by
 induction m with
 | zero => exact .end1
 | succ m ih => rw [Nat.mul_succ]; exact .one true ih
theorem zeros (m n : Nat) :
 Parse (rep false m ++ rep true (2*n+1)) (n+1+m) false := by
 induction m with
 | zero => exact odd n
 | succ m ih => exact .zero ih
theorem transition (m n : Nat) (j : Bool) :
 ∃ k, Parse ((rep false (2*(m-n)) ++ rep true (2*min m n+1)).drop j.toNat)
   k (j && decide (m ≤ n)) ∧ m ≤ k := by
 by_cases h : m ≤ n
 · rw [Nat.sub_eq_zero_of_le h,Nat.min_eq_left h,decide_eq_true h]
   cases j
   · exact ⟨_,odd m,by omega⟩
   · exact ⟨_,even m,by omega⟩
 · rw [Nat.min_eq_right (by omega : n ≤ m),decide_eq_false h,Bool.and_false]
   cases j
   · exact ⟨_,zeros (2*(m-n)) n,by omega⟩
   · rw [show 2*(m-n)=(2*(m-n)-1)+1 by omega]
     exact ⟨_,zeros (2*(m-n)-1) n,by omega⟩
#print axioms transition
abbrev Tests := List (Nat × Nat)
def pages (l : Tests) : Wd := l.flatMap (fun z => page (test z.1 z.2))
def code (l : Tests) : Wd := page [] ++ pages l
def result (l : Tests) := l.all (fun z => decide (z.1 ≤ z.2))
def budget (l : Tests) := (l.map Prod.fst).sum
theorem series (l : Tests) {r : Wd} {n : Nat} {b : Bool} (k : Path r n b) :
 ∃ m, Path (r ++ pages l) m (b && result l) ∧ n + budget l ≤ m := by
 induction l generalizing r n b with
 | nil => exact ⟨n,by simpa [result,pages] using k,by simp [budget]⟩
 | cons z l ih =>
   obtain ⟨m,j⟩ := z
   obtain ⟨i,e,d⟩ := transition m j b
   have h := Sweep145.join k (execute m j) (by simp [rep]) e
   obtain ⟨p,f,g⟩ := ih h
   refine ⟨p,?_,?_⟩
   · simpa [pages,result,List.append_assoc,Bool.and_assoc] using f
   · simp only [budget,List.map_cons,List.sum_cons] at g ⊢
     omega
theorem compiled (l : Tests) : ∃ n, Path (code l) n (result l) ∧ 1 + budget l ≤ n := by
 obtain ⟨n,h,b⟩ := series l (pageRead (.done []) .end0)
 exact ⟨n,by simpa [code] using h,b⟩
theorem grammar (l : Tests) : clean (code l) := by
 have b : clean (pages l) := by
   unfold pages
   induction l <;> simp [pageOK, *]
 exact Seal145.cat.mpr ⟨pageOK _,b⟩
def encode (l : Tests) := Seal145.input (code l)
theorem exactTests (l : Tests) :
 Closed (encode l) ∧ (detects (encode l) ↔ ∀ z ∈ l, z.1 ≤ z.2) := by
 obtain ⟨_,h,_⟩ := compiled l
 simpa [encode,result] using Seal145.native h (grammar l)
theorem equal (a b : Nat) :
 detects (encode [(a,b),(b,a)]) ↔ a=b := by
 rw [(exactTests _).2]
 simp; omega
#print axioms compiled
#print axioms exactTests
#print axioms equal
end Tests145
namespace Tests145
open Head45 Head45.Term Return47 Routes60 Indexed Stack143 Sweep145 Seal145
variable {α : Type}
def often (P : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ P i
theorem pigeon (P : Nat → Prop) (h : often P) (f : Nat → α)
 (l : List α) (all : ∀ i, P i → f i ∈ l) : ∃ a, often (fun i => P i ∧ f i = a) := by
 induction l generalizing P with
 | nil =>
   obtain ⟨i,_,e⟩ := h 0
   simpa using all i e
 | cons z l ih =>
   by_cases k : often (fun i => P i ∧ f i = z)
   · exact ⟨z,k⟩
   unfold often at k
   replace k : ∃ n, ∀ i, n ≤ i → P i → f i ≠ z := by
     apply Classical.byContradiction; intro bad; apply k; intro n
     apply Classical.byContradiction; intro b
     exact bad ⟨n,fun i a c e => b ⟨i,a,c,e⟩⟩
   obtain ⟨n,k⟩ := k
   have b : often (fun i => n ≤ i ∧ P i) := by
     intro m
     obtain ⟨i,r,e⟩ := h (max m n)
     exact ⟨i,by omega,by omega,e⟩
   obtain ⟨a,r⟩ := ih _ b (fun i e => (List.mem_cons.mp (all i e.2)).resolve_left (k i e.1 e.2))
   refine ⟨a,fun m => ?_⟩
   obtain ⟨i,d,c,g⟩ := r m
   exact ⟨i,d,c.2,g⟩
theorem collision (T : Nat → α → α) (l : List α) (all : ∀ x, x ∈ l) :
 ∃ i j, i < j ∧ ∀ x, T i x = T j x := by
 have b (s : List α) : ∃ P, often P ∧ ∀ i j, P i → P j → ∀ x ∈ s, T i x = T j x := by
   induction s with
   | nil => exact ⟨fun _ => True,fun n => ⟨n,by omega,trivial⟩,by simp⟩
   | cons a s ih =>
     obtain ⟨P,h,k⟩ := ih
     obtain ⟨z,r⟩ := pigeon P h (fun i => T i a) l (fun _ _ => all _)
     refine ⟨_,r,?_⟩
     intro i j e f x t
     cases List.mem_cons.mp t with
     | inl v => subst x; exact e.2.trans f.2.symm
     | inr v => exact k i j e.1 f.1 x v
 obtain ⟨P,h,k⟩ := b l
 obtain ⟨i,_,e⟩ := h 0
 obtain ⟨j,r,f⟩ := h (i+1)
 exact ⟨i,j,r,fun x => k i j e f x (all x)⟩
def treeState (s : α) (mul : α → α → α) : Term → α
 | S => s
 | atom _ => s
 | ap a b => mul (treeState s mul a) (treeState s mul b)
def context (s : α) (mul : α → α → α) : Wd → α → α
 | [],x => x
 | a::r,x => mul (treeState s mul (close (delta a))) (mul (mul s s) (mul s (context s mul r x)))
theorem effect (s : α) (mul : α → α → α) (l : Wd) (x : Term) :
 treeState s mul (close (cells l x)) = context s mul l (treeState s mul (close x)) := by
 induction l with
 | nil => rfl
 | cons a l ih => simp only [cells,cell,t,close,treeState,context,ih]
theorem comp (s : α) (mul : α → α → α) (l r : Wd) (x : α) :
 context s mul (l++r) x = context s mul l (context s mul r x) := by
 induction l with
 | nil => rfl
 | cons a l ih => simp only [List.cons_append,context,ih]
def blockM (m : Nat) := (rep false (2*m)).flatMap (fun b => doc (Op.put b))
def suffixN (n : Nat) := (rep true (2*n+1)).flatMap (fun b => doc (Op.put b)) ++ [a0,b0]
theorem decomposition (m n : Nat) :
 code [(m,n)] = [a0,b0] ++ (archive (deletes (2*n)) ++ (blockM m ++ suffixN n)) := by
 simp [code,pages,page,test,archive,Stack143.build,List.reverse_append,List.flatMap_append,
   List.flatMap_map,blockM,suffixN,List.append_assoc]
#print axioms decomposition
theorem strictSeparation (s : α) (mul : α → α → α) (states : List α)
 (finite : ∀ x, x ∈ states) :
 ∃ i j, i < j ∧ treeState s mul (encode [(i,i)]) = treeState s mul (encode [(j,i)]) ∧
   detects (encode [(i,i)]) ∧ ¬ detects (encode [(j,i)]) := by
 obtain ⟨i,j,h,b⟩ := collision (fun m => context s mul (blockM m)) states finite
 refine ⟨i,j,h,?_,by rw [(exactTests _).2]; simp,by rw [(exactTests _).2]; simp; omega⟩
 have fixed (m : Nat) :
   treeState s mul (encode [(m,i)]) =
   mul (treeState s mul (close o))
     (mul (treeState s mul (close (t (S ⬝ Sweep145.drive))))
       (mul (mul s s) (context s mul (code [(m,i)] ++ [a0,g0]) (treeState s mul (close (atom 0))))) ) := by
   rw [← effect]; rfl
 rw [fixed i,fixed j,decomposition,decomposition]
 simp only [comp]
 rw [show ∀ x, context s mul (blockM i) x = context s mul (blockM j) x from b]
#print axioms strictSeparation
end Tests145
