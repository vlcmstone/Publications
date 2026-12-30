import Threshold47
namespace Bank49
open Return47 Head45 Head45.Term
set_option maxHeartbeats 2000000
def cap (p h : Term) := d S ⬝ (S ⬝ (s p ⬝ d h))
def rho (p h v : Term) := S ⬝ (s p ⬝ d h) ⬝ d v
def H (x v : Term) := s x ⬝ t v
def relay (x : Term) := t x ⬝ (f0 ⬝ t x)
def perm (f : Term) := delta f ⬝ f0
def rep (g : Term) : Nat → Term → Term
  | 0,x => x
  | n+1,x => cell g (rep g n x)
def Back (y x : Term) := ∀ v, Go (y ⬝ t v) x (t v)
def D (p h : Term) : Nat → Term → Prop
  | 0,y => ∀ v, ∃ w, Go (y ⬝ d v) v (rho p h w)
  | n+1,y => ∀ v, ∃ z, Go (y ⬝ d v) v (t z) ∧ D p h n z ∧ Back z v
variable {p h x y z a b : Term} {n i : Nat}
theorem forward (f : ∀ v, Go (y ⬝ d v) x (d v)) (u : D p h n x) : D p h n y := by
  cases n with
  | zero =>
    intro v
    obtain ⟨w,g⟩ := u v
    exact ⟨w,(f v).thenGo g⟩
  | succ n =>
    intro v
    obtain ⟨w,g,k,l⟩ := u v
    exact ⟨w,(f v).thenGo g,k,l⟩
theorem vt (x y : Term) : Back (view x (t y)) x :=
  fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩
theorem vd (x y : Term) : Back (view x (d y)) y :=
  fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩
theorem bank (p h : Term) (n : Nat) : D p h n (rep o n (cap p h)) := by
  induction n with
  | zero => exact fun v => ⟨v,14,fun _ => ⟨_,rfl⟩⟩
  | succ n ih =>
    let q := rep o n (cap p h)
    intro v
    refine ⟨view q (d v),⟨13,fun _ => ⟨_,rfl⟩⟩,?_,vd q v⟩
    exact forward (fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩) ih
theorem skip (u : D p h n x) : D p h n (cell pop x) := by
  cases n with
  | zero =>
    intro v
    obtain ⟨w,g⟩ := u (view x (d v))
    have f : Go (cell pop x ⬝ d v) x (d (view x (d v))) := ⟨46,fun _ => ⟨_,rfl⟩⟩
    exact ⟨w,(f.thenGo g).thenGo ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  | succ n =>
    intro v
    obtain ⟨w,g,k,l⟩ := u (view x (d v))
    have f : Go (cell pop x ⬝ d v) x (d (view x (d v))) := ⟨46,fun _ => ⟨_,rfl⟩⟩
    exact ⟨w,(f.thenGo g).thenGo (vd x v w),k,fun r => (l r).thenGo (vd x v r)⟩
theorem skips (u : D p h n x) (i : Nat) : D p h n (rep pop i x) := by
  induction i with
  | zero => exact u
  | succ _ ih => exact skip ih
theorem kd (u : D p h n x) (a : Term) : D p h n (K a x) :=
  forward (fun _ => ⟨12,fun _ => ⟨_,rfl⟩⟩) u
theorem hd (u : D p h n x) (v : Term) : D p h n (H x v) :=
  forward (fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩) u
theorem ht (x v : Term) : Back (H x v) x := fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩
theorem takeOne (u : D p h (n+1) y) (x : Term) :
    ∃ z, Go (cell pop x ⬝ t y) x (t z) ∧ D p h n z ∧ Back z x := by
  obtain ⟨z,g,k,l⟩ := u (view x (t y))
  have f : Go (cell pop x ⬝ t y) y (d (view x (t y))) := ⟨39,fun _ => ⟨_,rfl⟩⟩
  exact ⟨z,(f.thenGo g).thenGo (vt x y z),k,fun r => (l r).thenGo (vt x y r)⟩
theorem takeZero (u : D p h 0 y) (x : Term) :
    ∃ w, Go (cell pop x ⬝ t y) x (rho p h w) := by
  obtain ⟨w,g⟩ := u (view x (t y))
  have f : Go (cell pop x ⬝ t y) y (d (view x (t y))) := ⟨39,fun _ => ⟨_,rfl⟩⟩
  exact ⟨w,(f.thenGo g).thenGo ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
theorem withdraw (i n : Nat) (u : D p h (n+i) y) (x : Term) :
    ∃ z, Go (rep pop i x ⬝ t y) x (t z) ∧ D p h n z ∧ (0 < i → Back z x) := by
  induction i generalizing y with
  | zero => exact ⟨y,⟨0,fun _ => ⟨_,rfl⟩⟩,u,fun l => False.elim (Nat.lt_irrefl _ l)⟩
  | succ i ih =>
    obtain ⟨z,f,k,l⟩ := takeOne u (rep pop i x)
    cases i with
    | zero => exact ⟨z,f,k,fun _ => l⟩
    | succ i =>
      obtain ⟨w,g,q,r⟩ := ih k
      exact ⟨w,f.thenGo g,q,fun _ => r (Nat.succ_pos _)⟩
theorem short (i : Nat) (u : D p h i y) (x : Term) :
    ∃ w, Go (rep pop (i+1) x ⬝ t y) x (rho p h w) := by
  induction i generalizing y with
  | zero => exact takeZero u x
  | succ i ih =>
    obtain ⟨z,f,k,_⟩ := takeOne u (rep pop (i+1) x)
    obtain ⟨w,g⟩ := ih k
    exact ⟨w,f.thenGo g⟩
def Answer (p h : Term) (n : Nat) (a : Term) :=
  ∃ z, Go a p (t z) ∧ D p h n z
theorem before {v : Term} (g : Go a b v) (q : Answer p h n (b ⬝ v)) : Answer p h n a := by
  obtain ⟨z,k,l⟩ := q
  exact ⟨z,g.thenGo k,l⟩
theorem equal (u : D p h n x) (w : Term) : Answer p h n (K o x ⬝ rho p h w) := by
  refine ⟨s x ⬝ rho p h w,⟨32,fun _ => ⟨_,rfl⟩⟩,?_⟩
  exact forward (fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩) u
def probe (i : Nat) (x : Term) := rep pop i (K o x)
theorem exactTest (u : D p h i x) : Answer p h i (pop ⬝ probe i x) := by
  let q := probe i x
  have f : Go (pop ⬝ q) q (d q) := ⟨25,fun _ => ⟨_,rfl⟩⟩
  have r : D p h i q := skips (kd u o) i
  cases i with
  | zero =>
    obtain ⟨w,g⟩ := r q
    exact before (f.thenGo g) (equal u w)
  | succ i =>
    obtain ⟨z,g,k,_⟩ := r q
    obtain ⟨w,l⟩ := short i k (K o x)
    exact before ((f.thenGo g).thenGo l) (equal u w)
theorem greater (u : D p h n x) (lt : i < n) :
    ∃ z, Go (pop ⬝ probe i x) x (t z) ∧ D p h n z := by
  let q := probe i x
  have f : Go (pop ⬝ q) q (d q) := ⟨25,fun _ => ⟨_,rfl⟩⟩
  have r : D p h n q := skips (kd u o) i
  have l : n = n-(i+1)+i+1 := by rw [Nat.add_assoc,Nat.sub_add_cancel lt]
  rw [l] at r
  obtain ⟨z,g,k,_⟩ := r q
  obtain ⟨w,j,_,_⟩ := withdraw i (n-(i+1)) k (K o x)
  exact ⟨H x w,((f.thenGo g).thenGo j).thenGo ⟨23,fun _ => ⟨_,rfl⟩⟩,hd u w⟩
end Bank49
