import Bypass
namespace Reflection
open Multi Head45 Head45.Term Return47
inductive One : Term → Term → Prop
| root (a b c) : One (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
| left {a b} (c) : One a b → One (a ⬝ c) (b ⬝ c)
| right {a b} (c) : One a b → One (c ⬝ a) (c ⬝ b)
inductive Serial : Term → Term → Prop
| refl (a) : Serial a a
| step {a b c} : One a b → Serial b c → Serial a c
variable {x y : Term}
theorem small (h : One x y) : Par x y := by
  induction h with
  | root => exact .fire (same _) (same _) (same _)
  | left _ _ ih => exact .app ih (same _)
  | right _ _ ih => exact .app (same _) ih
theorem spread (h : Serial x y) : Reach x y := by
  induction h with
  | refl => exact .refl _
  | step k _ ih => exact .step (small k) ih
theorem serial (h : Steps x y) : Serial x y := by
  induction h with
  | refl => exact .refl _
  | step f g a l h0 ih =>
    have aux {a b : Term} (k : One a b) : One (plug a l) (plug b l) := by
      clear ih h0
      induction l generalizing a b with
      | nil => exact k
      | cons c _ i => exact i (.left c k)
    exact .step (aux (.root _ _ _)) ih
theorem serialHit {pre : W} (h : Fixed pre) : Hit Serial pre x ↔ Hit Steps pre x := by
  constructor
  · rintro ⟨l,k⟩
    exact (reflectHit h).mp ⟨l,spread k⟩
  · rintro ⟨l,k⟩
    exact ⟨l,serial k⟩
theorem singleFork : One start other :=
  .left _ (.left _ (.right _ (.left _ (.right _ (.root F F F)))))
#print axioms serialHit
#print axioms singleFork
end Reflection
