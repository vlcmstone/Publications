import Grove
namespace OrderCheck
open Routes60
theorem noIndependentEmptiness {α : Type} (out : Nat → Bits → List α)
    (cat : ∀ n x y, out n (x++y) = out n x ++ out n y) :
    ¬ ∀ s, (∃ n, out n s = []) ↔ Strict.stops Strict.A (0,s) := by
  intro claim
  obtain ⟨n,h⟩ := (claim Strict.b).mpr Strict.stopA
  apply Strict.liveA
  apply (claim Strict.a).mp
  refine ⟨n,?_⟩
  change out n ([true] ++ ([true] ++ [false])) = [] at h
  change out n ([true] ++ ([false] ++ [true])) = []
  rw [cat,cat,List.append_eq_nil_iff,List.append_eq_nil_iff] at h ⊢
  exact ⟨h.1,h.2.2,h.2.1⟩
theorem applies (f : Bool → Bits) :
    ¬ ∀ s, (∃ n, Grove.generations f n s = []) ↔ Strict.stops Strict.A (0,s) :=
  noIndependentEmptiness _ (Grove.distributes f)
#print axioms noIndependentEmptiness
#print axioms applies
end OrderCheck
