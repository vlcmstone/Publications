import RelayForest

/- A needed lower bound on head length pulls back along an arbitrary
   development. The first step either survived or was already taken. -/
namespace Relay.Fibre
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}

def Span (k : Nat) (x : Tree) := ∃ y, orbit x k=some y
def Live (x : Tree) := ∀ k, Span k x

theorem peel (g : Span (k+1) x) : ∃ t, H x=some t ∧ Span k t := by
  obtain ⟨z,f⟩ := g
  cases e : H x with
  | none =>
    have off (j : Nat) : orbit x (j+1)=none := by
      induction j with
      | zero => exact e
      | succ _ h => rw [orbit,h];rfl
    rw [off] at f;contradiction
  | some t => exact ⟨_,rfl,z,by rwa [← Free.shift e]⟩

theorem cost (e : H x=some y) (g : Span k y) : Span (k+1) x := by
  obtain ⟨z,h⟩ := g
  exact ⟨_,by rw [Free.shift e];exact h⟩

theorem shorten (g : Span (k+1) x) : Span k x := by
  obtain ⟨z,e⟩ := g
  rw [orbit] at e
  cases h : orbit x k with
  | none => rw [h] at e;contradiction
  | some t => exact ⟨_,h⟩

theorem pull (f : Path x y) (g : Span k y) : Span k x := by
  induction k generalizing x y with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    rcases Cone.splitPath f with p|⟨t,h,q⟩
    · obtain ⟨z,e,w⟩ := peel g
      obtain ⟨a,h,j⟩ := Free.commute p e
      exact cost h (ih j w)
    · exact cost h (ih q (shorten g))

theorem carry (g : Span k x) (s : List Tree) : Span k (chain x s) := by
  induction k generalizing x with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨t,e,w⟩ := peel g
    exact cost (Growth.delta e s).1 (ih w)

theorem advance (f : LargePath 2 m x y) (p : 0<m) (g : Span k y) : Span (k+1) x := by
  cases f with
  | nil => contradiction
  | go h _ t => exact cost h (pull (Debris.reach t) g)

theorem Live.down (h : Live x) (f : Path x y) : Live y := by
  intro k
  induction k generalizing y with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨z,e⟩ := Projection.productive f h
    exact cost e (ih (f.trans (.more (headStep e) (.nil _))))

theorem Live.up (h : Live y) (f : Path x y) : Live x := fun k => pull f (h k)
theorem Live.wide (h : Live x) : 3≤ar x := by
  obtain ⟨_,f,_⟩ := peel (h 1)
  exact Nat.le_of_not_gt (fun b => by rw [(inactive _ b).1] at f;contradiction)

theorem Live.extra (h : Live x) (s : List Tree) : Live (chain x s) := fun k => carry (h k) s

theorem terminal (g : Done v w x) : Live x := by
  intro k
  induction k with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨t,d,_⟩ := active u (Beacon.high (g.2 u (Free.path h)).1)
    exact ⟨t,by rw [orbit,h];exact d⟩

theorem node (law : Service.Laws v) (g : Node v p M u c ids x) : Live x := by
  intro k
  induction k generalizing c ids x with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨m,br,r,pos,f,_,e⟩ := Canopy.branch law g
    obtain ⟨y,h,b⟩ := e false
    have d : Span k y := by
      unfold Outcome at b
      split at b
      · exact terminal b k
      · exact ih b
    exact advance f pos (carry (pull h d) (br true::r))

theorem waitArm (law : Service.Laws v) (h : Forest.Wait v p M u c i x) : Live x := by
  obtain ⟨_,_,_,y,f,d⟩ := h
  apply Live.up (y:=y) _ f
  unfold Outcome at d
  split at d
  · exact terminal d
  · exact node law d

theorem side (law : Service.Laws v) (h : Forest.Side v p M u q c i x) : Live x := by
  induction q generalizing i c x with
  | leaf => exact waitArm law h
  | fork a b ih _ =>
    rw [Forest.Side] at h
    unfold Canopy.Edge at h
    split at h
    · exact terminal h
    · obtain ⟨a,b,t,rfl,_,_,f,_⟩ := h
      exact (ih f).extra (b::t)

#print axioms Relay.Fibre.pull
#print axioms Relay.Fibre.Live.down
#print axioms Relay.Fibre.Live.up
#print axioms Relay.Fibre.Live.wide
#print axioms Relay.Fibre.Live.extra
#print axioms Relay.Fibre.terminal
#print axioms Relay.Fibre.node
#print axioms Relay.Fibre.waitArm
#print axioms Relay.Fibre.side
end Relay.Fibre
