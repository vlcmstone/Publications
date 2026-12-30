import Callback
namespace Callback
open Head45 Head45.Term Return47 Routes60 Dir
set_option maxHeartbeats 6000000
structure Follow (x y : Term) : Prop where
  normal : ∀ j, Go (x ⬝ t j) y (t j)
  extra : ∀ a b, Go (x ⬝ msg a b) y (msg a b)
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
  exact execOp ((g.thenGo (h.normal x)).thenGo j) (passStored ⟨fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨12,fun _ => ⟨_,rfl⟩⟩⟩ f)
    (passR (viewVia _ _) b)
theorem takeB (a : Walk u p q B l (op i w::r)) : Walk u p q i (w++l) (w++r) := by
  obtain ⟨x,g,b,⟨y,h,f⟩⟩ := a
  have j : Go (cell (op i w) y ⬝ d x) (op i w) (view y (d x)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  have k : Via (view y (d x)) y := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
  exact execOp ((g.thenGo (h.rd x)).thenGo j) (passStored ⟨fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨10,fun _ => ⟨_,rfl⟩⟩⟩ b) (passR k f)

end Callback
