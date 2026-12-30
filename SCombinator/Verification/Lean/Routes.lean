import Return47
namespace Routes60
open Head45 Head45.Term Return47
set_option maxHeartbeats 4000000
abbrev Wd := List Term
inductive Dir | A | B | C
open Dir
def send : Dir → Term → Term | A => t | B => d | C => e
def cmd : Dir → Term | A => o | B => pop | C => peek
def cells : Wd → Term → Term
 | [],x => x
 | a::r,x => cell a (cells r x)
def make : Wd → Term → Term
 | [],a => a
 | g::r,a => make r (install a (row g))
def op (i : Dir) (w : Wd) := make w (cmd i)
theorem fold (w : Wd) (a x : Term) : Go (make w a ⬝ x) a (cells w x) := by
  induction w generalizing a with
  | nil => exact ⟨0,fun _ => ⟨_,rfl⟩⟩
  | cons g r ih =>
    have f : Go (install a (row g) ⬝ cells r x) a (cell g (cells r x)) := ⟨6,fun _ => ⟨_,rfl⟩⟩
    exact (ih _).thenGo f
def Next (x y : Term) := ∀ j, Go (x ⬝ t j) y (t j)
def Left (p : Term) : Wd → Term → Prop
 | [],x => Next x p
 | g::l,x => ∃ y, Next x (cell g y) ∧ Left p l y
def Right (p : Term) : Wd → Term → Prop
 | [],x => Via x p
 | g::l,x => ∃ y, Via x (cell g y) ∧ Right p l y
def At (u p q : Term) (i : Dir) (l r : Wd) :=
  ∃ x, Go u x (send i x) ∧ Left p l x ∧ Right q r x
variable {u p q x y : Term} {l r : Wd} {i : Dir} {w : Wd}
theorem passL (g : Next x y) (a : Left p l y) : Left p l x := by
  cases l with
  | nil => exact fun v => (g v).thenGo (a v)
  | cons _ l =>
    obtain ⟨z,k,f⟩ := a
    exact ⟨z,fun v => (g v).thenGo (k v),f⟩
theorem passR (g : Via x y) (a : Right q r y) : Right q r x := by
  cases r with
  | nil => exact g.chain a
  | cons _ r =>
    obtain ⟨z,k,f⟩ := a
    exact ⟨z,g.chain k,f⟩
theorem pushL (w : Wd) (a : Left p l x) : Left p (w++l) (cells w x) := by
  induction w with
  | nil => exact a
  | cons _ w ih => exact ⟨_,fun _ => ⟨0,fun js => ⟨js,rfl⟩⟩,ih⟩
theorem pushR (w : Wd) (a : Right q r x) : Right q (w++r) (cells w x) := by
  induction w with
  | nil => exact a
  | cons _ w ih => exact ⟨_,ident _,ih⟩
theorem act (f : Go u (op i w) x) (a : Left p l x) (b : Right q r x) :
    At u p q i (w++l) (w++r) := by
  have h (z : Term) : Go (cmd i ⬝ z) z (send i z) := by
    cases i
    · exact ⟨3,fun _ => ⟨_,rfl⟩⟩
    · exact ⟨25,fun _ => ⟨_,rfl⟩⟩
    · exact ⟨22,fun _ => ⟨_,rfl⟩⟩
  exact ⟨_,(f.thenGo (fold _ _ _)).thenGo (h _),pushL _ a,pushR _ b⟩
theorem left (a : At u p q A (op i w::l) r) : At u p q i (w++l) (w++r) := by
  obtain ⟨x,g,⟨y,h,f⟩,b⟩ := a
  have j : Go (cell (op i w) y ⬝ t x) (op i w) (view y (t x)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  exact act ((g.thenGo (h x)).thenGo j) (passL (fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩) f)
    (passR (viewVia _ _) b)
theorem rightStep (a : At u p q B l (op i w::r)) : At u p q i (w++l) (w++r) := by
  obtain ⟨x,g,b,⟨y,h,f⟩⟩ := a
  have j : Go (cell (op i w) y ⬝ d x) (op i w) (view y (d x)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  have k : Via (view y (d x)) y := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
  exact act ((g.thenGo (h.rd x)).thenGo j) (passL (fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩) b) (passR k f)
theorem retain (a : At u p q C l (op i w::r)) : At u p q i (w++l) (w++op i w::r) := by
  obtain ⟨x,g,b,⟨y,h,f⟩⟩ := a
  have j : Go (cell (op i w) y ⬝ e x) (op i w) (view y (e x)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  have k : Via (view y (e x)) x := ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
  exact act ((g.thenGo (h.re x)).thenGo j) (passL (fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩) b)
    (passR k ⟨y,h,f⟩)
def seed (p q : Term) (l r : Wd) := o ⬝ plain (cells l p) (cells r q)
theorem start (p q : Term) (l r : Wd) : At (seed p q l r) p q A l r := by
  have a : Left p [] p := fun _ => ⟨0,fun js => ⟨js,rfl⟩⟩
  have b : Right q [] q := ident _
  have f := pushL l a
  have g := pushR r b
  rw [List.append_nil] at f g
  exact ⟨plain (cells l p) (cells r q),⟨3,fun _ => ⟨_,rfl⟩⟩,
    passL (plainT _ _) f,passR (plainVia _ _) g⟩
end Routes60
