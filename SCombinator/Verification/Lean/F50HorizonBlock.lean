import F50Horizon

/- The two blocking forms D and P are different. P forbids every
   compound argument when the second operand is compound. -/
namespace Fixed50.Horizon
open Bare hiding D
open Bare.Tree Relay LeftmostH
open Fixed50.Returns (D P R ne two pair call inclusion second separate blocked_pair)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d t x y p q u v i j : Tree} {n : Nat}

theorem cutWide (e : R a b x p q) (h : D a) :
    ∃ i j u v, R i j x u v ∧ R u v (app b x) p q := by
  cases e with
  | leaf => simp [D,ar] at h
  | unary => simp [D,ar] at h
  | wide _ k r => exact ⟨_,_,_,_,k,r⟩

theorem pending (e : R a b x p q) (h : D a) (f : b ≠ S) (u : P x) :
    Heavy p ∧ Heavy q := by
  obtain ⟨i,j,y,z,m,l⟩ := cutWide e h
  have t := present (.inr u)
  by_cases k : i=S
  · subst i
    have r := (single m).1
    subst y
    exact (blocked_pair l (second m) (.inr ⟨u,by simp⟩)).elim
  have g : y ≠ tiny := by
    rcases thick m k t with ⟨b,_⟩|⟨_,_,rfl,_⟩
    · exact nonTiny (.inl b.wide)
    · exact fun a => t (app.inj a).2
  obtain ⟨_,d,c⟩ := bigLetter l (nonempty m (.inr t)) (second m) (two f x)
  exact ⟨c (.inl g),d⟩

theorem unaryHeavy (e : R a b x p q) (h : P a) (f : b ≠ S) :
    Heavy p ∧ Heavy q := by
  obtain ⟨d,k,rfl⟩ := h
  have j : x=S := by
    by_cases w : x=S
    · exact w
    · exact (blocked_pair e f (.inr ⟨⟨d,k,rfl⟩,w⟩)).elim
  subst x
  have s : R d S (app b S) p q := by
    cases e with
    | unary r => exact r
    | wide g => simp [D,ar] at g
  obtain ⟨i,j,u,v,m,l⟩ := cutWide s k
  have a : D (app b S) := two f _
  have g : Lg u := by
    by_cases z : i=S
    · subst i; rw [(single m).1]; exact .inl a
    rcases thick m z (ne a) with ⟨c,_⟩|⟨_,_,rfl,_⟩
    · exact .inl c.wide
    · exact .inr ⟨_,a,rfl⟩
  rcases g with w|w
  · exact pending l w (second m) ⟨_,a,rfl⟩
  · exact (blocked_pair l (second m) (.inr ⟨w,by simp⟩)).elim

theorem noTinyPair (m : R i j x u v) (c : j ≠ S ∨ Lg i) :
    u ≠ tiny ∨ D v := by
  rcases c with h|k|⟨d,k,rfl⟩
  · by_cases s : i=S
    · subst i
      rw [(single m).2]
      exact .inr (two h x)
    exact .inl (nonTiny (firstLarge m s h).1)
  · obtain ⟨_,_,a,b,u,t⟩ := cutWide m k
    by_cases z : a=S
    · subst a
      exact .inr (by rw [(single t).2]; exact two (second u) _)
    have l := (thick t z (by simp)).resolve_right (fun g => second u g.2.1)
    exact .inl (nonTiny (.inl l.1.wide))
  · cases m with
    | unary r =>
      rcases thick r (ne k) (by simp) with ⟨a,_⟩|e
      · exact .inl (nonTiny (.inl a.wide))
      · exact (nonTiny (.inl k) e.1).elim
    | wide h => simp [D,ar] at h

theorem bothWide (g : R i j x u v) (e : R u v (app b x) p q) (f : b ≠ S)
    (w : u ≠ S) : E p ∧ Heavy q ∧ (j ≠ S ∨ Lg i → Heavy p) := by
  obtain ⟨r,h,k⟩ := bigLetter e w (second g) (two f x)
  exact ⟨r,h,fun c => k (noTinyPair g c)⟩

#print axioms Fixed50.Horizon.cutWide
#print axioms Fixed50.Horizon.pending
#print axioms Fixed50.Horizon.unaryHeavy
#print axioms Fixed50.Horizon.noTinyPair
#print axioms Fixed50.Horizon.bothWide
end Fixed50.Horizon
