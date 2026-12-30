import Serial
namespace DualRun
open Registers Registers.Edit Head45 Head45.Term Return47 Routes60 Dir Indexed Callback
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {w : List Edit} {m n : Nat} {p q g x j : Term}
def Both (w : List Edit) (g q x : Term) :=
  Left (cell (install pop (rows g)) S) (tape w ++ os 9) x ∧ Right q (tape w ++ os 9) x
def raw (w : List Edit) (g q : Term) := cells (tape w ++ os 9) (base g q)
theorem init (w : List Edit) (g q : Term) : Both w g q (raw w g q) := by
  have a := pushL (tape w ++ os 9) (show Left (cell (install pop (rows g)) S) [] (base g q) from plainT _ _)
  have b := pushR (tape w ++ os 9) (show Right q [] (base g q) from plainVia _ _)
  rw [List.append_nil] at a b
  exact ⟨a,b⟩
def header (x j : Term) := K j (cell o x)
def boot (x p : Term) := readY (header x (checkX p))
theorem probeX (h : Run w m n) (hx : Both w g q x) {v : Term} (fwd : Via v (cell o x)) (back : Next v p) :
    ∃ z, if m = 0 then Go (loan 10 ⬝ v) q (d z) else Go (loan 10 ⬝ v) p (t z) := by
  have f : Right q (a0 :: (tape w ++ os 9)) (cell o x) := ⟨x,ident _,hx.2⟩
  have a : Right q (a0 :: (tape w ++ os 9)) v :=
    passR fwd f
  have st := act (i:=B) (w:=ls 10) (u:=loan 10 ⬝ v)
    (show Go (loan 10 ⬝ v) (loan 10) v from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left p [] v from back) a
  rw [List.append_nil] at st
  have k := lb (ra (drainL 10 st))
  by_cases e : m = 0
  · subst m
    obtain ⟨z,l,_,r⟩ := pair 9 (balance (l:=[]) h (r:=os 9) k)
    exact ⟨z,l.thenGo (r.rd z)⟩
  · have eq : tape w ++ os 9 = tape w ++ (os 9 ++ []) := by simp
    rw [eq] at k
    obtain ⟨_,z,l,r,_⟩ := live h 9 (by omega) (l:=[]) (r:=[]) k
    exact ⟨z,by simp only [e, ↓reduceIte];exact l.thenGo (r z)⟩
theorem testY (h : Run w m n) (hx : Both w g q x) (j : Term) :
    let y := header x j
    ∃ z, Go (readY y) (if n = 0 then g else j) z ∧ Next z y ∧
      (n ≠ 0 → Via z (cell o x)) := by
  let y := header x j
  let u := readY y
  let k := install pop (rows g)
  let c := checkpoint y
  let tail := x
  have st : Go u o (view tail (s c)) := by
    exact ⟨41,fun _ => ⟨_,rfl⟩⟩
  have f := hx.1
  have a : At u (cell k S) c A (tape w ++ os 9) [] :=
    ⟨_,st.thenGo (show Go (o ⬝ view tail (s c)) (view tail (s c)) (t (view tail (s c))) from
      ⟨3,fun _ => ⟨_,rfl⟩⟩),passL (fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩) f,
      show Via (view tail (s c)) c from ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,
      fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩⟩
  obtain ⟨z,i,bk,r⟩ := zerosL 9 (l:=[]) (print w a)
  let v := view S (t z)
  let d0 := K g v
  have call := (i.thenGo (bk z)).thenGo (show Go (cell k S ⬝ t z) d0 (d d0) from
    ⟨34,fun _ => ⟨_,rfl⟩⟩)
  have walk : Walk u d0 c B [] (bills w ++ []) := ⟨d0,call,
    show Follow d0 d0 from ⟨fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨0,fun _ => ⟨_,rfl⟩⟩⟩,
    passR (Preserve.kv _ _) (passR (viewVia _ _) r)⟩
  obtain ⟨a1,run1,lf,rt⟩ := settleY h walk
  have last := (run1.thenGo (rt.rd a1)).thenGo (show Go (c ⬝ d a1) a1 (msg y a1) from
    ⟨_,request _ _⟩)
  cases n with
  | zero =>
    exact ⟨resume y v a1,(last.thenGo (lf.extra y a1)).thenGo ⟨_,guard _ _ _ _⟩,
      fun _ => ⟨_,returnTo _ _ _ _⟩,fun e => False.elim (e rfl)⟩
  | succ n =>
    obtain ⟨x1,bx,_⟩ := lf
    let arg := s (cell o x) ⬝ neg x1 y a1
    have j1 : Go (cell pop x1 ⬝ msg y a1) y (neg x1 y a1) := ⟨40,fun _ => ⟨_,rfl⟩⟩
    have j2 : Go (y ⬝ neg x1 y a1) j arg := ⟨16,fun _ => ⟨_,rfl⟩⟩
    exact ⟨arg,((last.thenGo (bx.extra y a1)).thenGo j1).thenGo j2,
      fun _ => ⟨14,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,
        fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩⟩
theorem joint (h : Run w m n) (hx : Both w g q x) (p : Term) :
    ∃ z, Go (boot x p) (if n = 0 then g else if m = 0 then q else p) z ∧
      (n ≠ 0 → m ≠ 0 → Via z (cell o x) ∧ Next z (header x (checkX p))) := by
  obtain ⟨z0,a,b,c⟩ := testY h hx (checkX p)
  by_cases e : n = 0
  · simp only [e, ↓reduceIte] at a
    exact ⟨z0,by simp only [e, ↓reduceIte]; exact a,fun ne => False.elim (ne e)⟩
  simp only [e, ↓reduceIte] at a ⊢
  have b1 : Go (checkX p ⬝ z0) (loan 10) (K p z0) := ⟨6,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨z,k⟩ := probeX h hx ((Preserve.kv p _).chain (c e))
    (show Next (K p z0) (K p z0) from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
  by_cases d : m = 0
  · simp only [d, ↓reduceIte] at k ⊢
    exact ⟨_,(a.thenGo b1).thenGo k,by simp⟩
  simp only [d, ↓reduceIte] at k ⊢
  have b2 : Go (K p z0 ⬝ t z) p (Bank49.H z0 z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
  exact ⟨_,((a.thenGo b1).thenGo k).thenGo b2,
    fun _ _ => ⟨(Preserve.hv _ _).chain (c e),fun i => (Bank49.ht _ _ i).thenGo (b i)⟩⟩
theorem recover (h : Run w (m+1) n) (hx : Both w g q x) (v : Term) :
    ∃ z, Go (header x (checkX p) ⬝ t v) p z ∧
      Via z (cell o x) ∧ Next z (cell o x) := by
  let a := Bank49.H (cell o x) v
  have b : Go (header x (checkX p) ⬝ t v) (loan 10) (K p a) :=
    ⟨17,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨z,k⟩ := probeX h hx ((Preserve.kv p _).chain (Preserve.hv (cell o x) v))
    (show Next (K p a) (K p a) from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
  simp only [Nat.succ_ne_zero, ↓reduceIte] at k
  have l : Go (K p a ⬝ t z) p (Bank49.H a z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
  exact ⟨_,(b.thenGo k).thenGo l,(Preserve.hv a z).chain (Preserve.hv _ _),
    fun i => (Bank49.ht _ _ i).thenGo (Bank49.ht _ _ i)⟩
def pad (w : List Edit) (e : Edit) := ((w ++ [incX]) ++ [decX]) ++ [e]
theorem layout (w : List Edit) (e : Edit) :
    tape (pad w e) = body e ++ (a0 :: tape w) := by
  simp [pad,tape,Registers.body,Registers.code,List.append_assoc]
inductive Move : Edit → Nat → Nat → Nat → Nat → Prop
 | ix {i j} : Move incX i j (i+1) j
 | iy {i j} : Move incY i j i (j+1)
 | dx {i j} : Move decX (i+1) j i j
 | dy {i j} : Move decY i (j+1) i j
variable {e : Edit} {a b : Nat}
theorem advance (h : Run w m n) (r : Move e m n a b) : Run (pad w e) a b := by
  have v := Run.dx (Run.ix h)
  cases r with
  | ix => exact .ix v
  | iy => exact .iy v
  | dx => exact .dx v
  | dy => exact .dy v
theorem push (hx : Both w g q x) {z : Term} (v : Via z (cell o x)) (l : Next z (cell o x)) :
    Both (pad w e) g q (cells (body e) z) := by
  unfold Both
  rw [layout,List.append_assoc,List.cons_append]
  exact ⟨pushL _ ⟨x,l,hx.1⟩,pushR _ ⟨x,v,hx.2⟩⟩
theorem resumeBoth (h : Run w (m+1) n) (hx : Both w g q x)
    (ok : n ≠ 0 ∨ g = o) (e : Edit) (j : Term) :
    let a := write e j
    ∃ z, Go (boot x a) a z ∧ Via z (cell o x) ∧ Next z (cell o x) := by
  let a := write e j
  obtain ⟨v,f,k⟩ := joint h hx a
  obtain ⟨y,c⟩ : ∃ y, Go (boot x a) (header x (checkX a)) (t y) := by
    cases n with
    | zero =>
      have d := ok.resolve_left (by simp)
      subst g
      obtain ⟨z,u,b,_⟩ := testY h hx (checkX a)
      have t0 : Go (o ⬝ z) z (t z) := ⟨3,fun _ => ⟨_,rfl⟩⟩
      exact ⟨z,(u.thenGo t0).thenGo (b z)⟩
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at f
      obtain ⟨y,r⟩ := returnWriter e j v
      exact ⟨_,(f.thenGo r).thenGo ((k (by omega) (by omega)).2 y)⟩
  obtain ⟨z,u,i,l⟩ := recover (p:=a) h hx y
  exact ⟨_,c.thenGo u,i,l⟩
def nextWriter (e : Edit) (p : Term) := write e (checkX p)
theorem transition (h : Run w (m+1) n) (hx : Both w g q x)
    (ok : n ≠ 0 ∨ g = o) (r : Move e (m+1) n a b) (p : Term) :
    Run (pad w e) a b ∧ ∃ y, Both (pad w e) g q y ∧
      Go (boot x (nextWriter e p)) emit (checkpoint (header y (checkX p))) := by
  obtain ⟨z,f,v,l⟩ := resumeBoth h hx ok e (checkX p)
  refine ⟨advance h r,_,push hx v l,f.thenGo ?_⟩
  exact (fold (a0 :: body e) _ z).thenGo ⟨10,fun _ => ⟨_,rfl⟩⟩
#print axioms transition
open Reflection Multi
def chain : List Edit → Term
 | [] => flag 2
 | a::r => nextWriter a (chain r)
inductive Eval : List Edit → Nat → Nat → Nat → Prop
 | endY {l : List Edit} {m : Nat} : Eval l m 0 0
 | endX {l : List Edit} {n : Nat} : Eval l 0 (n+1) 1
 | done {m n : Nat} : Eval [] (m+1) (n+1) 2
 | more {l : List Edit} {m n : Nat} {e : Edit} {a b i : Nat} : Move e (m+1) (n+1) a b → Eval l a b i → Eval (e::l) (m+1) (n+1) i
def seed (w l : List Edit) := boot (raw w (flag 0) (flag 1)) (chain l)
theorem finite {l : List Edit} {i : Nat} (v : Eval l m n i)
    (h : Run w m n) (hx : Both w (flag 0) (flag 1) x) :
    ∃ z, Go (boot x (chain l)) (flag i) z := by
  induction v generalizing w x with
  | endY =>
    obtain ⟨z,f,_⟩ := joint h hx (chain _)
    exact ⟨z,f⟩
  | endX =>
    obtain ⟨z,f,_⟩ := joint h hx (chain _)
    exact ⟨z,f⟩
  | done =>
    obtain ⟨z,f,_⟩ := joint h hx (flag 2)
    exact ⟨z,f⟩
  | @more l m n e a b i r _ ih =>
    obtain ⟨h1,y,hy,f⟩ := transition h hx (.inl (by omega)) r (chain l)
    obtain ⟨z,u⟩ := ih h1 hy
    exact ⟨z,f.thenGo u⟩
theorem output {l : List Edit} {i : Nat} (v : Eval l m n i) (h : Run w m n)
    (r : W) (j : Nat) :
    Hit Serial (target j) (plug (seed w l) r) ↔ mark j = mark i := by
  obtain ⟨z,⟨k,t⟩⟩ := finite v h (init w _ _)
  obtain ⟨tail,f⟩ := t r
  have a := sound f
  rw [treeSp,treeSp] at a
  have b : Hit Steps (target i) (plug (seed w l) r) := ⟨z::tail,a⟩
  rw [serialHit (rigid j)]
  constructor
  · intro p
    exact unique ((reflectHit (rigid j)).mpr p) ((reflectHit (rigid i)).mpr b)
  · intro p
    unfold target at b ⊢
    rw [p]
    exact b
#print axioms output
theorem total (l : List Edit) (m n : Nat) : ∃ i, i < 3 ∧ Eval l m n i := by
  induction l generalizing m n with
  | nil =>
    cases n with
    | zero => exact ⟨0,by decide,.endY⟩
    | succ n =>
      cases m with
      | zero => exact ⟨1,by decide,.endX⟩
      | succ m => exact ⟨2,by decide,.done⟩
  | cons e l ih =>
    cases n with
    | zero => exact ⟨0,by decide,.endY⟩
    | succ n =>
      cases m with
      | zero => exact ⟨1,by decide,.endX⟩
      | succ m =>
        suffices ∃ a b, Move e (m+1) (n+1) a b by
          obtain ⟨a,b,t⟩ := this
          obtain ⟨i,k,r⟩ := ih a b
          exact ⟨i,k,.more t r⟩
        cases e with
        | incX => exact ⟨_,_,.ix⟩
        | incY => exact ⟨_,_,.iy⟩
        | decX => exact ⟨_,_,.dx⟩
        | decY => exact ⟨_,_,.dy⟩
theorem pureChain (l : List Edit) : Indexed.pure (chain l) = true := by
  induction l with
  | nil => decide
  | cons e l ih =>
    have aux (r : Wd) (u : Term) (hu : Indexed.pure u = true) :
        Indexed.pure (make r u) = Indexed.pure (make r S) := by
      suffices ∀ a b, Indexed.pure a = Indexed.pure b → Indexed.pure (make r a) = Indexed.pure (make r b) from
        this u S hu
      induction r with
      | nil => exact fun _ _ h => h
      | cons a r i =>
        intro a b h
        apply i
        simp only [row,install,Indexed.pure,h]
    unfold chain nextWriter Registers.write
    rw [aux]
    · cases e <;> decide
    · simp only [rows,List.cons_append,List.nil_append,install,checkX,pack,Indexed.pure,ih,Bool.and_true]; decide
theorem closed (w l : List Edit) : Indexed.pure (seed w l) = true := by
  have eq : ∀ a b, Indexed.pure a = Indexed.pure b →
      Indexed.pure (boot (raw w (flag 0) (flag 1)) a) =
      Indexed.pure (boot (raw w (flag 0) (flag 1)) b) := by
    intro a b h
    simp only [boot,readY,checkpoint,header,K,s,t,checkX,install,rows,pack,Indexed.pure,h]
  exact (eq (chain l) (flag 2) (by rw [pureChain];decide)).trans (pureSeed w)
#print axioms closed
end DualRun
