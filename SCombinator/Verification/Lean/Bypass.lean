import TransferClosed
namespace Reflection
open Multi Head45 Head45.Term Return47
def start := S ⬝ flag 0 ⬝ S ⬝ S
def altered := F ⬝ F ⬝ (F ⬝ F)
def other := S ⬝ (S ⬝ altered ⬝ S) ⬝ S ⬝ S
theorem fork :
    Indexed.pure start = true ∧ Indexed.pure other = true ∧
    ¬ Strict.target (target 0) (spine start []) ∧ Hit Steps (target 0) start ∧
    Par start other ∧ ∀ j, ¬ Hit Reach (target j) other := by
  refine ⟨by decide,by decide,?_,⟨[S,S ⬝ S],.step (flag 0) S S [] (.refl _)⟩,
    .app (.app (.app .leaf (.app (.app .leaf (.fire (same F) (same F) (same F))) .leaf))
    .leaf) .leaf,?_⟩
  · rintro ⟨_,l,e⟩
    change [flag 0,S,S] = A :: mark 0 :: l at e
    cases e
  intro j hit
  obtain ⟨k,s,g,h⟩ := (exact (rigid j)).mp hit
  cases k with
  | zero =>
    simp only [run,Option.some.injEq] at g
    subst s
    obtain ⟨_,l,e⟩ := h
    change [S ⬝ altered ⬝ S,S,S] = A :: mark j :: l at e
    cases e
  | succ k =>
    cases k with
    | zero =>
      change some (S,[altered,S,S,S ⬝ S]) = some s at g
      cases g
      obtain ⟨_,l,e⟩ := h
      change [altered,S,S,S ⬝ S] = A :: mark j :: l at e
      cases e
    | succ k =>
      have u : Locked s := locked (n:=k) (s:=(S,[S,S,F,F ⬝ F,S,S ⬝ S,S ⬝ S]))
        ⟨rfl,.aux .base (.more .base .base)⟩ g
      obtain ⟨_,l,e⟩ := h
      have b := u.2
      rw [e] at b
      cases b with
      | main _ f _ => exact notMark j f
#print axioms fork
end Reflection
