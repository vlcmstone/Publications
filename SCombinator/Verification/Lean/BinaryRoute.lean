import Rewind144
namespace BinaryRoute
open Head45 Head45.Term Return47 Routes60 Dir Bank49
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
variable {u x y z p q a b h j : Term} {l r w v : Wd} {n m k c f : Nat} {i o : Dir}

/-- Cost on the concrete S spine with arbitrary additional arguments. -/
def Within (n : Nat) (u x y : Term) := ∃ k, k ≤ n ∧ Pre k u x y
theorem Within.weaken (g : Within n u x y) (e : n ≤ m) : Within m u x y := by
  obtain ⟨k,d,t⟩ := g
  exact ⟨k,Nat.le_trans d e,t⟩
theorem Within.cat (g : Within n u x y) (f : Within m (x ⬝ y) p q) :
    Within (n+m) u p q := by
  obtain ⟨_,d,t⟩ := g
  obtain ⟨_,b,r⟩ := f
  exact ⟨_,Nat.add_le_add d b,Preserve.timed t r⟩

inductive LeftQ : Term → Prop
 | standard (x : Term) : LeftQ (t x)
 | strong (p x : Term) : LeftQ (rho p S x)
inductive RightQ : Term → Prop
 | take (x : Term) : RightQ (d x)
 | keep (x : Term) : RightQ (e x)
 | other (x : Term) : RightQ (s x)

variable {Q : Term → Prop}
def Pass (Q : Term → Prop) (n : Nat) (x y : Term) :=
  ∀ a, Q a → Within n (x ⬝ a) y a
theorem Pass.id (Q : Term → Prop) (x : Term) (n : Nat) : Pass Q n x x :=
  fun _ _ => ⟨0,Nat.zero_le _,fun _ => ⟨_,rfl⟩⟩
theorem Pass.cat (g : Pass Q n x y) (b : Pass Q m y z) : Pass Q (n+m) x z :=
  fun _ r => (g _ r).cat (b _ r)
theorem Pass.up (g : Pass Q n x y) (b : n ≤ m) : Pass Q m x y :=
  fun _ r => (g _ r).weaken b

/-- Same bound on every link to a cell and on the empty interface. -/
def Rep (Q : Term → Prop) (n : Nat) (p : Term) : Wd → Term → Prop
 | [],x => Pass Q n x p
 | h::l,x => ∃ y, Pass Q n x (cell h y) ∧ Rep Q n p l y
theorem Rep.up (g : Rep Q n p l x) (b : n ≤ m) : Rep Q m p l x := by
  induction l generalizing x with
  | nil => exact Pass.up g b
  | cons _ l ih =>
    obtain ⟨y,d,h⟩ := g
    exact ⟨y,d.up b,ih h⟩
theorem Rep.pre (g : Rep Q n p l y) (b : Pass Q m x y) : Rep Q (n+m) p l x := by
  cases l with
  | nil => rw [Nat.add_comm]; exact b.cat g
  | cons _ l =>
    obtain ⟨z,d,h⟩ := g
    exact ⟨z,(b.cat d).up (by omega),h.up (by omega)⟩
theorem Rep.push (g : Rep Q n p l x) (w : Wd) : Rep Q n p (w++l) (cells w x) := by
  induction w with
  | nil => exact g
  | cons _ w ih => exact ⟨_,Pass.id _ _ _,ih⟩
theorem Rep.graft (g : Rep Q n y w x) (b : Rep Q m p l y) :
    Rep Q (m+n) p (w++l) x := by
  induction w generalizing x with
  | nil => exact b.pre g
  | cons _ w ih =>
    obtain ⟨z,d,h⟩ := g
    exact ⟨z,d.up (by omega),ih h⟩

/-- The selected witness at restart follows the old entry in exactly
    8+9, 7+8, or 6+7 steps. Its cost is independent of z. -/
abbrev back (q x p z : Term) := s (Rewind144.snap q x) ⬝ rho p S z
theorem bypass (q x p z : Term) : Pass RightQ 17 (back q x p z) x := by
  intro a t
  cases t with
  | take => exact ⟨17,by decide,fun _ => ⟨_,rfl⟩⟩
  | keep => exact ⟨15,by decide,fun _ => ⟨_,rfl⟩⟩
  | other => exact ⟨13,by decide,fun _ => ⟨_,rfl⟩⟩
theorem commit (g : Rep RightQ n a r x) (b : Rep RightQ c (back q x p z) w y) :
    Rep RightQ (n+17+c) a (w++r) y :=
  b.graft (g.pre (bypass _ _ _ _))
theorem restart (q x p z j : Term) : Pre 16 (back q x p z ⬝ t j) p (t j) :=
  fun _ => ⟨_,rfl⟩
theorem miss (q x z j : Term) :
    Pre 15 (s (Rewind144.snap q x) ⬝ t z ⬝ t j) q (t x) :=
  fun _ => ⟨_,rfl⟩
theorem query (q x h : Term) :
    Pass RightQ 21 (K h (Rewind144.snap q x)) x := by
  intro a t
  cases t with
  | take => exact ⟨21,by decide,fun _ => ⟨_,rfl⟩⟩
  | keep => exact ⟨19,by decide,fun _ => ⟨_,rfl⟩⟩
  | other => exact ⟨17,by decide,fun _ => ⟨_,rfl⟩⟩

theorem installCost (w : Wd) (a x : Term) :
    Pre (6*w.length) (make w a ⬝ x) a (cells w x) := by
  induction w generalizing a with
  | nil => exact fun _ => ⟨_,rfl⟩
  | cons g r ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact Preserve.timed (ih (install a (row g))) (fun _ => ⟨_,rfl⟩)
def State (u p q : Term) (n c : Nat) (i : Dir) (l r : Wd) :=
  ∃ x, Within c u x (send i x) ∧ Rep LeftQ n p l x ∧ Rep RightQ n q r x
theorem act (f : Within c u (op i w) x) (a : Rep LeftQ n p l x)
    (b : Rep RightQ n q r x) :
    State u p q n (c+6*w.length+25) i (w++l) (w++r) := by
  have g : Within (6*w.length) (op i w ⬝ x) (cmd i) (cells w x) :=
    ⟨_,Nat.le_refl _,installCost _ _ _⟩
  have e (y : Term) : Within 25 (cmd i ⬝ y) y (send i y) := by
    cases i
    · exact ⟨3,by decide,fun _ => ⟨_,rfl⟩⟩
    · exact ⟨25,by decide,fun _ => ⟨_,rfl⟩⟩
    · exact ⟨22,by decide,fun _ => ⟨_,rfl⟩⟩
  exact ⟨_,(f.cat g).cat (e _),a.push _,b.push _⟩

inductive Read : Dir → Wd → Wd → Dir → Wd → Wd → Nat → Prop
 | left {i : Dir} {data l r : Wd} : Read A (op i data::l) r i (data++l) (data++r) (6*data.length+28)
 | right {i : Dir} {data l r : Wd} : Read B l (op i data::r) i (data++l) (data++r) (6*data.length+28)
 | peek {i : Dir} {data l r : Wd} : Read C l (op i data::r) i (data++l) (data++op i data::r) (6*data.length+28)
theorem step (st : State u p q n c i l r) (rd : Read i l r o w v f) :
    State u p q (n+18) (c+n+f) o w v := by
  obtain ⟨x,g,a,b⟩ := st
  cases rd with
  | @left i data l r =>
    obtain ⟨y,h,t1⟩ := a
    have left : Pass LeftQ 18 (view y (t x)) y := by
      intro _ j; cases j
      · exact ⟨9,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨11,by decide,fun _ => ⟨_,rfl⟩⟩
    have right : Pass RightQ 18 (view y (t x)) x := by
      intro _ j; cases j
      · exact ⟨11,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨10,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨9,by decide,fun _ => ⟨_,rfl⟩⟩
    have j : Within 3 (cell (op o data) y ⬝ t x) (op o data) (view y (t x)) :=
      ⟨3,by decide,fun _ => ⟨_,rfl⟩⟩
    rw [show c+n+(6*data.length+28) = c+n+3+6*data.length+25 by omega]
    exact act ((g.cat (h _ (.standard x))).cat j) (t1.pre left)
      (b.pre right)
  | @right i data l r =>
    obtain ⟨y,h,t1⟩ := b
    have left : Pass LeftQ 18 (view y (d x)) x := by
      intro _ j; cases j
      · exact ⟨7,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨9,by decide,fun _ => ⟨_,rfl⟩⟩
    have right : Pass RightQ 18 (view y (d x)) y := by
      intro _ j; cases j
      · exact ⟨18,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨17,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨16,by decide,fun _ => ⟨_,rfl⟩⟩
    have j : Within 3 (cell (op o data) y ⬝ d x) (op o data) (view y (d x)) :=
      ⟨3,by decide,fun _ => ⟨_,rfl⟩⟩
    rw [show c+n+(6*data.length+28) = c+n+3+6*data.length+25 by omega]
    exact act ((g.cat (h _ (.take x))).cat j) (a.pre left)
      (t1.pre right)
  | @peek i data l r =>
    obtain ⟨y,h,t1⟩ := b
    have left : Pass LeftQ 18 (view y (e x)) x := by
      intro _ j; cases j
      · exact ⟨6,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨8,by decide,fun _ => ⟨_,rfl⟩⟩
    have right : Pass RightQ 18 (view y (e x)) x := by
      intro _ j; cases j
      · exact ⟨15,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨13,by decide,fun _ => ⟨_,rfl⟩⟩
      · exact ⟨11,by decide,fun _ => ⟨_,rfl⟩⟩
    have j : Within 3 (cell (op o data) y ⬝ e x) (op o data) (view y (e x)) :=
      ⟨3,by decide,fun _ => ⟨_,rfl⟩⟩
    rw [show c+n+(6*data.length+28) = c+n+3+6*data.length+25 by omega]
    exact act ((g.cat (h _ (.keep x))).cat j) (a.pre left)
      (Rep.pre ⟨y,h,t1⟩ right)
#print axioms bypass
#print axioms commit
#print axioms step
end BinaryRoute
