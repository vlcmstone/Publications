import F50Tracked
import F50Waves

/- Once a fixed regular request succeeds, its witness is stable in the
   physical cone. An absent witness in a finite prefix is inconclusive. -/
namespace Fixed50.Spatial
open Bare Relay Physical Free
open Relay.Question (DFA found)
open Relay.Interleaved (Across)
open Fixed50.Queries (accepts)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n m : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}
  {x y : Tree} {f : Nat → Tree}

theorem seen (Q : DFA n m) (g : 0<n) (e : Path (atInput q M z) x)
    (a : accepts Q g x=true) :
    found Q Q.start (View.target q M z) ∧ ∀ y, Path x y → accepts Q g y=true := by
  obtain ⟨s,t,b,c⟩ := (Screen.regular Q g e).2.1.mp a
  have law := Screen.renamed q M z
  refine ⟨⟨s,t,(Journal.promoted law e (.nil _) b).1,c⟩,?_⟩
  intro y h
  exact (Screen.regular Q g (e.trans h)).2.1.mpr ⟨s,t,(Journal.promoted law e h b).2,c⟩

theorem deadline (Q : DFA n m) (g : 0<n) (h : found Q Q.start (View.target q M z)) :
    ∃ k, ∀ j ≥ k, ∀ x y, Path (atInput q M z) x → Across j x y → accepts Q g y=true := by
  obtain ⟨s,t,a,b⟩ := h
  obtain ⟨k,_,_,_,d,_⟩ := Waves.single q M z s
  refine ⟨k,?_⟩
  intro j u x y r l
  exact (Screen.regular Q g (r.trans l.path)).2.1.mpr
    ⟨s,t,(d j u x y r l).2.trans a,b⟩

theorem eventual (Q : DFA n m) (g : 0<n) (d : Deadline.LocalFair f)
    (e : Path (atInput q M z) (f 0)) :
    found Q Q.start (View.target q M z) ↔ ∃ k, ∀ j ≥ k, accepts Q g (f j)=true := by
  have path (j) := e.trans (Beacon.span d.1 (Nat.zero_le j))
  constructor
  · rintro ⟨s,t,a,b⟩
    obtain ⟨_,_,_,_,_,v⟩ := Waves.single q M z s
    obtain ⟨k,c⟩ := v f d e
    exact ⟨k,fun j l => (Screen.regular Q g (path j)).2.1.mpr ⟨s,t,(c j l).2.trans a,b⟩⟩
  · rintro ⟨k,u⟩
    exact (seen Q g (path k) (u k le_rfl)).1

theorem reach (Q : DFA n m) (g : 0<n) (e : Path (atInput q M z) x) :
    Column.Recognized (accepts Q g) ∧
    (found Q Q.start (View.target q M z) ↔ ∃ t, Path x t ∧ accepts Q g t=true) ∧
    (found Q Q.start (View.target q M z) ↔ ∃ k, ∀ j ≥ k, ∀ t, Across j x t → accepts Q g t=true) := by
  have ready := fun h => deadline Q g (q:=q) (M:=M) (z:=z) h
  refine ⟨Queries.recognized Q g,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    obtain ⟨k,r⟩ := ready h
    have d := Interleaved.realize x k
    exact ⟨_,d.path,r _ le_rfl _ _ e d⟩
  · rintro ⟨t,d,a⟩
    exact (seen Q g (e.trans d) a).1
  · intro h
    obtain ⟨k,r⟩ := ready h
    exact ⟨k,fun _ l _ d => r _ l _ _ e d⟩
  · rintro ⟨k,r⟩
    have d := Interleaved.realize x k
    exact (seen Q g (e.trans d.path) (r _ le_rfl _ d)).1

#print axioms Fixed50.Spatial.seen
#print axioms Fixed50.Spatial.deadline
#print axioms Fixed50.Spatial.eventual
#print axioms Fixed50.Spatial.reach
end Fixed50.Spatial
