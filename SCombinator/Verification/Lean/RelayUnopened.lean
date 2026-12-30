import RelayMuted

/- No open tail can be created on the active head by a closed step.
   This is independent of the behaviour of speculative subterms. -/
namespace Relay.Veil
open Bare Bare.Tree Contract Growth
open Debris (Params Cargo cargo Silent)
open Drive (Big)
open Placement (Initial)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable {x y z a b : Tree} {n m i : Nat} {v : Env} {f g : Form} {q : Rule}

variable {V : Blocks.Version}
theorem small (i : Nat) : ¬ Birth.Owner V i (app S S) := by
  rintro ⟨_,e,w⟩
  cases e
  rcases w with ⟨_,k⟩|⟨j,_,_,_,k⟩
  · have d := Free.reflex k rfl
    cases d
  · exact (Ledger.broadPen V j).2 (Free.reflex k rfl)

theorem Closed.initial (q : Closed a b) (s : Markers.safe a) (h : Initial V a) : Initial V b := by
  induction q with
  | fire f g x e =>
    have nx : ∀ j, x ≠ Boot.marker j := by
      intro j k
      obtain ⟨z,w,_⟩ := h.2.2.1 j k
      cases w
    have ns (z : Tree) (j : Nat) : app z x ≠ Boot.marker j := by
      intro k
      cases s.2.2.2 j (app.inj k).2
    refine ⟨⟨h.1.1.2.1,h.2.1,fun j k => (nx j k).elim,?_⟩,
      ⟨h.1.2.1,h.2.1,fun j k => (nx j k).elim,?_⟩,
      fun j k => (ns _ j k).elim,fun j k => (ns _ j k).elim⟩
    · intro j k
      obtain ⟨z,w,_⟩ := h.1.1.2.2.1 j k
      cases w
    · intro j k
      rcases e with rfl|e
      · exact small j (h.1.2.2.1 j k)
      · exact e j k
  | left _ d ih =>
    refine ⟨ih s.1 h.1,h.2.1,fun j e => (h.2.2.1 j e).next d.step,?_⟩
    intro j e
    subst_vars
    exact ((Lock.one (Boot.rigid j)).2 _ d.step).elim

theorem under (l : List Tree) (h : Initial V (chain x l)) : Initial V x := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih => exact (ih (x:=app x a) h).1

theorem Steps.large (h : Steps n x y) : LargePath 2 n x y := by
  induction h with
  | nil => exact .nil _
  | go h b _ _ ih => exact .go h b ih

theorem Steps.initial (q : Steps n a b) (s : Markers.safe a) (h : Initial V a) : Initial V b := by
  induction q with
  | nil => exact h
  | go _ _ c _ ih => exact ih (Markers.closed c.step s) (c.initial s h)

theorem Closed.extra (g : Closed x y) (l : List Tree) : Closed (chain x l) (chain y l) := by
  induction l generalizing x y with
  | nil => exact g
  | cons a l ih => exact ih (.left a g)

theorem Steps.extra (g : Steps n x y) (l : List Tree) : Steps n (chain x l) (chain y l) := by
  induction g with
  | nil => exact .nil _
  | go h b k _ ih =>
    obtain ⟨d,w,_⟩ := delta h l
    exact .go d (by unfold broad;rw [w];exact b) (k.extra l) ih

theorem Steps.trans (g : Steps n x y) (h : Steps m y z) : Steps (n+m) x z := by
  induction g with
  | nil => simpa
  | go e b k _ ih => rw [Nat.succ_add]; exact .go e b k (ih h)

theorem Moves.thenDo (h : Moves n x y) (g : Moves m y z) : Moves (n+m) x z := by
  obtain ⟨l,c,t⟩ := h
  obtain ⟨r,d,u⟩ := g
  exact ⟨r++l,fun f e => (List.mem_append.mp e).elim (d f) (c f),
    by rw [← Growth.cat]; exact t.trans (u.extra l)⟩
theorem Runs.refl (x : Tree) : Runs x x := ⟨0,[],by simp [Silent],.nil _⟩
theorem Runs.trans (h : Runs x y) (g : Runs y z) : Runs x z := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := g
  exact ⟨_,i.thenDo j⟩

#print axioms Relay.Veil.small
#print axioms Relay.Veil.Closed.initial
#print axioms Relay.Veil.Steps.large
#print axioms Relay.Veil.Steps.initial
#print axioms Relay.Veil.Steps.extra
#print axioms Relay.Veil.Moves.thenDo
#print axioms Relay.Veil.Runs.trans
end Relay.Veil
