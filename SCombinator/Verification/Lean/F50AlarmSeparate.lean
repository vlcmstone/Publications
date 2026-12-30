import F50AlarmRank

/- A relation closed under both input letters and preserving only the
   presence of code 3 cannot relate distinct raw states. No product of
   pairs of states, and no minimizer, is required. -/
namespace Fixed50.AlarmSeparate
open Fixed50.AlarmRank (Base go code rank parent drop facts last)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {R : Base → Base → Prop} {x y : Base}
def Stable (R : Base → Base → Prop) :=
  ∀ x y, R x y → ∀ b,
    (code x.val b=3 ↔ code y.val b=3) ∧ R (go x b) (go y b)

theorem lower (s : Stable R) (h : R x y) (d : rank x.val≠0) :
    rank y.val≠0 ∧ rank y.val ≤ rank x.val := by
  suffices g : ∀ i, ∀ u v, R u v → rank u.val=i → i≠0 →
      rank v.val≠0 ∧ rank v.val ≤ i from g _ x y h rfl d
  intro i
  induction i with
  | zero => intro u v a e b; contradiction
  | succ i ih =>
    intro u v a e _
    obtain ⟨b,z⟩ := drop u (by omega)
    obtain ⟨f,k⟩ := s u v a b
    obtain ⟨p,t,m,_⟩ := facts v b
    by_cases w : i=0
    · have r : code u.val b=3 :=
        (facts u b).2.2.1.mpr ⟨by omega,by omega⟩
      obtain ⟨r₁,r₂⟩ := m.mp (f.mp r)
      exact ⟨r₁,by omega⟩
    · obtain ⟨r₁,r₂⟩ := ih _ _ k (by omega) w
      exact ⟨fun g => r₁ (t g),by omega⟩

theorem equal (s : Stable R) (h : R x y) : rank x.val=rank y.val := by
  have t : Stable (fun u v => R v u) := by
    intro u v k b
    obtain ⟨p,r⟩ := s v u k b
    exact ⟨p.symm,r⟩
  have g := lower s h
  have j := lower (x:=y) (y:=x) t h
  by_cases a : rank x.val=0
  · by_cases b : rank y.val=0
    · exact a.trans b.symm
    · exact ((j b).1 a).elim
  · exact Nat.le_antisymm (j (g a).1).2 (g a).2

theorem separate (s : Stable R) (h : R x y) : x=y := by
  suffices g : ∀ i, ∀ u v, R u v → rank u.val=i → u=v from g _ x y h rfl
  intro i
  induction i with
  | zero =>
    intro u v a e
    exact Subtype.ext (((last u).mp e).trans
      ((last v).mp ((equal s a).symm.trans e)).symm)
  | succ i ih =>
    intro u v a e
    obtain ⟨b,z⟩ := drop u (by omega)
    have r := (s u v a b).2
    have d := ih _ _ r (by omega)
    have m := (facts u b).2.2.2.1 z
    have n := (facts v b).2.2.2.1 (by rw [← d,z,equal s a])
    rw [d] at m
    exact Subtype.ext (m.symm.trans n)

#print axioms Fixed50.AlarmSeparate.lower
#print axioms Fixed50.AlarmSeparate.equal
#print axioms Fixed50.AlarmSeparate.separate
end Fixed50.AlarmSeparate
