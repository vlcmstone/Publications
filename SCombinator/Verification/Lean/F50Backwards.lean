import F50Integrity
import RelayOriginal

/- A scan which finds a pair with a productive left branch cannot have
   created the whole surrounded occurrence during its own search. -/
namespace Fixed50.Backwards
open Bare Bare.Tree Free Relay
open Relay.Early (Seek Has present missing)
open Relay.Look (scan arms)
open LeftmostH (ar)
open Growth (leaves positive)
open Relay.Markers (note)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {x y z a b d f g t : Tree}

def Kept (x : Tree) :=
  Markers.safe x ∧ Fixed50.Birth.Track (fun _ _ => True) x

theorem Kept.left (h : Kept (app x y)) : Kept x := ⟨h.1.1,h.2.1⟩
theorem Kept.right (h : Kept (app x y)) : Kept y := ⟨h.1.2.1,h.2.2.1⟩

theorem Kept.down (h : Kept x) (p : Path x y) : Kept y := by
  induction p with
  | nil => exact h
  | more e _ ih =>
    exact ih ⟨Markers.closed e h.1,Fixed50.Birth.transport e h.1 h.2
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)⟩

theorem start (w : Word) (p : Path (Physical.seed w) x) : Kept x :=
  ⟨Guard.physical w p,Fixed50.Birth.map (Fixed50.Origin.physical w p) (fun _ _ _ => trivial)⟩

def fork : Line := .old Bifurcate.fork
theorem forkIn : fork ∈ rows := List.mem_of_getElem? (i:=20) (by rfl)

theorem freshly (h : Kept (app (app (app S f) g) x)) (e : note (app g x)=some 8) :
    ar f=2 := by
  obtain ⟨_,_,u⟩ := Relay.Birth.found e
  have r : g=Boot.marker 8 := (app.inj u).1
  obtain ⟨k,w,m⟩ := h.2.1.2.2.1 8 r
  have fk := (app.inj w).2
  subst k
  rcases m with ⟨i,_⟩|⟨j,o,q,_,b⟩
  · contradiction
  have eq := Integrity.unique o forkIn q
  subst j
  rw [Integrity.fixedPen fork f b]
  rfl

theorem backwards (p : Clean.Head x y) (h : Kept x) (c : (Relay.Look.scan x).2=none)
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

theorem original (s : Seek x y) (h : Kept x) (j : arms (Relay.Look.scan y).2=some (a,b)) :
    ∃ t, note t=some 8 ∧ Has (app (app a b) t) x := by
  have g : (Relay.Look.scan y).2=some (app a b) ∧ 3≤ar a := by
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

theorem shrink (s : Seek x y) (h : Kept x) (j : arms (Relay.Look.scan y).2=some (a,b)) :
    leaves a < leaves x ∧ leaves b < leaves x := by
  obtain ⟨t,_,p⟩ := original s h j
  have k := p.size
  rw [leaves,leaves] at k
  have := Growth.positive t
  omega

#print axioms Fixed50.Backwards.Kept.down
#print axioms Fixed50.Backwards.start
#print axioms Fixed50.Backwards.freshly
#print axioms Fixed50.Backwards.backwards
#print axioms Fixed50.Backwards.original
#print axioms Fixed50.Backwards.shrink
end Fixed50.Backwards
