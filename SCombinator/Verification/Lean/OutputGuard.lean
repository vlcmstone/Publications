import LeftmostH
namespace OutputGuard
open Bare Bare.Tree Contract LeftmostH
def T := app S S
def F := app T S
def M := app F S
def J := app (app M F) F
def Y := app (app T F) F
inductive V : Tree → Prop where
 | f : V F
 | y : V Y
 | s {v} : V v → V (app S v)
 | a {v w} : V v → V w → V (app v w)
theorem colorV {v} (h : V v) : D v = .two ∨ D v = .dead := by
 induction h with
 | f => exact .inl rfl
 | y => exact .inr rfl
 | s _ ih => rcases ih with g|g <;> simp [D,g,join]
 | a _ _ ih jh => rcases ih with g|g <;> rcases jh with e|e <;> simp [D,g,e,join]
def Safe (a : Tree) := ∃ v x y r, V v ∧ V x ∧ V y ∧
 a = chain (app (app v x) y) r
theorem deadTail (a : Tree) (r : List Tree) (h : D a = .dead) : D (chain a r) = .dead := by
 induction r generalizing a with
 | nil => exact h
 | cons b r ih => exact ih (app a b) (by rw [D,h]; cases D b <;> rfl)
theorem closed {a} (h : Safe a) : D a = .dead ∧ ∃ b, L a = some b ∧ Safe b := by
 obtain ⟨v,x,y,r,hv,hx,hy,rfl⟩ := h
 constructor
 · apply deadTail
   rcases colorV hv with g|g <;> rcases colorV hx with e|e <;> cases u : D y <;> simp [D,g,e,u,join]
 · induction hv generalizing x y r with
   | f =>
     refine ⟨_,carry (app (app F x) y) (app (app (app S x) (app S x)) y)
       (by simp [F,T,ar]) rfl r,?_⟩
     exact ⟨_,_,_,r,.s hx,.s hx,hy,rfl⟩
   | y =>
     refine ⟨_,carry (app (app Y x) y) (app (app (app (app S F) (app F F)) x) y)
       (by simp [Y,T,ar]) rfl r,?_⟩
     exact ⟨_,_,_,y::r,.s .f,.a .f .f,hx,rfl⟩
   | @s v h _ =>
     exact ⟨_,carry (app (app (app S v) x) y) (app (app v y) (app x y))
       (by simp [ar]) rfl r,_,_,_,r,h,hy,.a hx hy,rfl⟩
   | @a v w _ hw ih _ => exact ih w x (y::r) hw hx
def first := app (app (app (app S S) T) F) F
def second := app (app (app S F) (app T F)) F
def after (a : Tree) := Safe a ∨ ∃ r, a = chain first r ∨ a = chain second r
theorem stable {a} (h : after a) : D a = .dead ∧ ∃ b, L a = some b ∧ after b := by
 rcases h with g|⟨r,rfl|rfl⟩
 · obtain ⟨e,b,u,w⟩ := closed g
   exact ⟨e,b,u,.inl w⟩
 · exact ⟨deadTail _ r rfl,_,carry first second (by decide) rfl r,.inr ⟨r,.inr rfl⟩⟩
 · exact ⟨deadTail _ r rfl,_,carry second (app (app F F) Y) (by decide) rfl r,
      .inl ⟨_,_,_,r,.f,.f,.y,rfl⟩⟩
theorem unique (r : List Tree) : D (chain J r) = .yes ∧
 ∀ i, ∃ b, iter (chain J r) (i+1) = some b ∧ D b = .dead := by
 refine ⟨(yes _).mpr ⟨F::F::r,rfl⟩,?_⟩
 intro i
 suffices v : ∃ b, iter (chain J r) (i+1) = some b ∧ after b by
   obtain ⟨b,e,g⟩ := v; exact ⟨b,e,(stable g).1⟩
 induction i with
 | zero => exact ⟨_,carry J first (by decide) rfl r,.inr ⟨r,.inl rfl⟩⟩
 | succ i ih =>
   obtain ⟨b,e,h⟩ := ih
   obtain ⟨c,u,v⟩ := (stable h).2
   exact ⟨c,by rw [iter,e]; exact u,v⟩
#print axioms unique
end OutputGuard
