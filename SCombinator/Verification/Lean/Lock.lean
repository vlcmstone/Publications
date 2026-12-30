import Shield
namespace Lock
open Bare Bare.Tree LeftmostH Free OutputGuard
variable {a b c t : Tree}
def core (i : Bool) := app (app S (if i then app S T else S)) S
def key (i : Bool) := app (app S (core i)) S
def tag (i : Bool) := app S (key i)
def hard (a : Tree) := (∀ b, ¬Step a b) ∧ (∀ b, ¬Step b a)
theorem leaf : hard S := ⟨fun _ h => (by cases h),fun _ h => by cases h⟩
theorem one (p : hard a) : hard (app S a) := by
 constructor
 · intro b h; cases h with
   | left _ e => cases e
   | right _ e => exact p.1 _ e
 · intro b h; cases h with
   | left _ e => cases e
   | right _ e => exact p.2 _ e
theorem two (p : hard a) : hard (app (app S a) S) := by
 constructor
 · intro b h; cases h with
   | left _ e => exact (one p).1 _ e
   | right _ e => cases e
 · intro b h; cases h with
   | left _ e => exact (one p).2 _ e
   | right _ e => cases e
theorem hk (i : Bool) : hard (key i) := by
 cases i
 · exact two (two leaf)
 · exact two (two (one (one leaf)))
def safe : Tree → Prop
 | S => True
 | app x y => safe x ∧ safe y ∧ (y=S → ar x < 2 ∨ x=F) ∧ (∀ i, y=key i → x=S)
theorem closed (e : Step a b) (h : safe a) : safe b := by
 induction e with
 | here f g x =>
   have p : ∀ i, x ≠ key i := by
     intro i u; cases h.2.2.2 i u
   by_cases j : x = S
   · subst x
     rcases h.2.2.1 rfl with u|u
     · simp [ar] at u
     · cases u; simp [safe,ar,key,core]
   · refine ⟨⟨h.1.1.2.1,h.2.1,fun v => (j v).elim,fun i v => (p i v).elim⟩,
       ⟨h.1.2.1,h.2.1,fun v => (j v).elim,fun i v => (p i v).elim⟩,by simp,?_⟩
     intro i v; unfold key at v; cases v; contradiction
 | left _ e ih =>
   refine ⟨ih h.1,h.2.1,fun v => ?_,fun i v => ?_⟩
   · rcases h.2.2.1 v with u|u
     · left; rwa [deficient e (by omega)]
     · subst_vars; exact ((two leaf).1 _ e).elim
   · have := h.2.2.2 i v; subst_vars; cases e
 | right _ e ih =>
   exact ⟨h.1,ih h.2.1,fun v => (by subst_vars; cases e),
     fun i v => by subst_vars; exact ((hk i).2 _ e).elim⟩
def plain : Tree → Prop
 | S => True
 | app x _ => ∀ i, x ≠ tag i
theorem keep (e : Step a b) (h : safe a) (p : plain a) : plain b := by
 cases e with
 | here f g x =>
   intro i v
   unfold tag at v
   cases v
   cases h.2.2.2 i rfl
 | left _ e => intro i v; subst_vars; exact (one (hk i)).2 _ e
 | right => exact p
theorem forever (e : Path a b) (h : safe a) (p : plain a) : plain b := by
 induction e with
 | nil => exact p
 | more e _ ih => exact ih (closed e h) (keep e h p)
end Lock
