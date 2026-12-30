import RelayAim

/- An open assembly, with its adjacent positive tag, cannot be one
   of the applications created by a step before first exposure. -/
namespace Relay.Early
open Bare Bare.Tree Free
open Look (scan arms)
open LeftmostH (ar)
open Blocks (Version)
open Growth (leaves positive)
open Markers (note)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Version} {x y z a b d f g t : Tree}

def Kept (v : Version) (x : Tree) :=
  Markers.safe x ∧ Birth.Track v (fun _ _ => True) x

theorem Kept.left (h : Kept v (app x y)) : Kept v x := ⟨h.1.1,h.2.1⟩
theorem Kept.right (h : Kept v (app x y)) : Kept v y := ⟨h.1.2.1,h.2.2.1⟩

theorem Kept.down (h : Kept v x) (p : Path x y) : Kept v y := by
  induction p with
  | nil => exact h
  | more e _ ih =>
    exact ih ⟨Markers.closed e h.1,Birth.transport e h.1 h.2
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)⟩

def Has (t : Tree) : Tree → Prop
  | S => t=S
  | app a b => t=app a b ∨ Has t a ∨ Has t b

theorem Has.size (h : Has t x) : leaves t ≤ leaves x := by
  induction x with
  | S => rw [Has] at h;rw [h]
  | app a b l r =>
    rw [Has] at h
    rcases h with e|e|e
    · rw [e]
    · have := l e;rw [leaves];omega
    · have := r e;rw [leaves];omega

theorem missing (h : (scan (app x y)).2=none) :
    (scan x).2=none ∧ note y ≠ some 8 := by
  rw [scan] at h
  cases t : note y with
  | none => rw [t] at h;exact ⟨h,by simp⟩
  | some i =>
    rw [t] at h
    by_cases b : i=8
    · simp [b] at h
    · simp [b] at h ⊢;exact h

theorem present (h : (scan x).2=some a) :
    ∃ t, note t=some 8 ∧ Has (app a t) x := by
  induction x with
  | S => contradiction
  | app x b ih _ =>
    rw [scan] at h
    cases t : note b with
    | none =>
      rw [t] at h
      obtain ⟨_,j,k⟩ := ih h
      exact ⟨_,j,.inr (.inl k)⟩
    | some i =>
      rw [t] at h
      by_cases m : i=8
      · subst i;simp at h;subst a
        exact ⟨b,t,.inl rfl⟩
      · simp [m] at h
        obtain ⟨_,j,k⟩ := ih h
        exact ⟨_,j,.inr (.inl k)⟩

theorem freshly (h : Kept v (app (app (app S f) g) x)) (e : note (app g x)=some 8) :
    ar f=2 := by
  obtain ⟨_,_,u⟩ := Birth.found e
  have r : g=Boot.marker 8 := (app.inj u).1
  obtain ⟨k,w,m⟩ := h.2.1.2.2.1 8 r
  have fk := (app.inj w).2
  subst k
  rcases m with ⟨i,_⟩|⟨j,o,q,_,b⟩
  · contradiction
  have eq := Attribution.unique o Bifurcate.present q
  subst j
  rw [Attribution.fixedPen v Bifurcate.fork f b]
  rfl

theorem backwards (p : Clean.Head x y) (h : Kept v x) (c : (scan x).2=none)
    (w : 3≤ar a) (k : note t=some 8) (q : Has (app (app a b) t) y) :
    Has (app (app a b) t) x := by
  induction p with
  | fire f g x =>
    have off := (missing c).2
    rw [Has,Has,Has] at q
    rcases q with e|((e|u|u)|(e|u|u))
    · have j := freshly h ((congrArg note (app.inj e).2.symm).trans k)
      have f₁ := (app.inj (app.inj e).1).1
      subst f;omega
    · exact (off ((congrArg note (app.inj e).2.symm).trans k)).elim
    · exact .inr (.inl (.inr (.inl (.inr (.inr u)))))
    · exact .inr (.inr u)
    · exact (off ((congrArg note (app.inj e).2.symm).trans k)).elim
    · exact .inr (.inl (.inr (.inr u)))
    · exact .inr (.inr u)
  | left z _ ih =>
    obtain ⟨u,n⟩ := missing c
    rw [Has] at q
    rcases q with e|e|e
    · exact (n ((congrArg note (app.inj e).2.symm).trans k)).elim
    · exact .inr (.inl (ih h.left u e))
    · exact .inr (.inr e)

theorem Seek.original (s : Seek x y) (h : Kept v x) (j : arms (scan y).2=some (a,b)) :
    ∃ t, note t=some 8 ∧ Has (app (app a b) t) x := by
  have g : (scan y).2=some (app a b) ∧ 3≤ar a := by
    unfold arms at j
    split at j
    · rename_i l r k
      split at j
      · cases j; exact ⟨k,by assumption⟩
      · contradiction
    · contradiction
  induction s with
  | stop => exact present g.1
  | more u e _ ih =>
    obtain ⟨_,k,p⟩ := ih (h.down (.more (headStep e) (.nil _))) j g
    exact ⟨_,k,backwards (Clean.head e) h u.1 g.2 k p⟩

theorem Seek.shrink (s : Seek x y) (h : Kept v x) (j : arms (scan y).2=some (a,b)) :
    leaves a < leaves x ∧ leaves b < leaves x := by
  obtain ⟨t,_,p⟩ := s.original h j
  have k := p.size
  rw [leaves,leaves] at k
  have := positive t
  omega

#print axioms Relay.Early.Kept.down
#print axioms Relay.Early.freshly
#print axioms Relay.Early.backwards
#print axioms Relay.Early.Seek.original
#print axioms Relay.Early.Seek.shrink
end Relay.Early
