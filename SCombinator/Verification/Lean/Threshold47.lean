import Pure47
namespace Return47
def threshold : Prog → Nat
  | .fin => 1
  | .up r => threshold r - 1
  | .down r => threshold r + 1
  | .look r => max 1 (threshold r)
  | .sub m c a p => if threshold c ≤ m then threshold p else threshold a

theorem cutoff (c : Prog) (n : Nat) : eval c n = true ↔ threshold c ≤ n := by
  induction c generalizing n with
  | fin => cases n with
    | zero => exact ⟨fun h => (by cases h), fun h => by cases h⟩
    | succ n => exact iff_of_true rfl (Nat.succ_pos n)
  | up r ih => rw [eval,threshold,ih]; exact Nat.sub_le_iff_le_add.symm
  | down r ih =>
    cases n with
    | zero => exact ⟨fun h => (by cases h), fun h => by cases h⟩
    | succ n => rw [eval,threshold,ih]; exact Nat.succ_le_succ_iff.symm
  | look r ih =>
    cases n with
    | zero => exact ⟨fun h => (by cases h), fun h => False.elim (Nat.not_succ_le_zero _ (Nat.max_le.mp h).1)⟩
    | succ n => rw [eval,threshold,ih]; exact ⟨fun h => Nat.max_le.mpr ⟨Nat.succ_pos _,h⟩,fun h => (Nat.max_le.mp h).2⟩
  | sub m c a p ic ia ip =>
    rw [eval,threshold]
    cases e : eval c m
    · have h : ¬ threshold c ≤ m := fun l => Bool.false_ne_true (e.symm.trans ((ic m).mpr l))
      simp only [Bool.false_eq_true, ite_false, ite_eq_right h]
      exact ia n
    · simp only [ite_true, ite_eq_left ((ic m).mp e)]
      exact ip n

theorem thresholdReturn (c : Prog) (a p b y : Head45.Term) (m : Nat) :
    Out (call (code b c) a p b m ⬝ Head45.t y)
      (if threshold c ≤ m then p else a) y := by
  have h := nested c a p b y m
  cases e : eval c m
  · have l : ¬ threshold c ≤ m := fun k => Bool.false_ne_true (e.symm.trans ((cutoff c m).mpr k))
    rw [ite_eq_right l]
    rw [ite_eq_right (fun k => Bool.false_ne_true (e.symm.trans k))] at h
    exact h
  · rw [ite_eq_left ((cutoff c m).mp e)]
    rw [ite_eq_left e] at h
    exact h
#print axioms thresholdReturn
end Return47
