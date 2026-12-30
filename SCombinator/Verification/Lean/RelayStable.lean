import RelayRegion
import RelayDiamond

/- Starting at any descendant, every bounded set of addresses can be
   settled together. No assertion about a transient observation. -/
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

open Forest (Stage view Request)
abbrev Reader (n : Nat) := Tree → Bits → Option (Look.Label n)
def Settles (start : Tree) (read : Reader n) (goal : Bits → Option (Look.Label n)) :=
  ∀ k x, Path start x → ∃ y, Path x y ∧
    ∀ z, Path y z → ∀ s : Bits, s.length ≤ k → read z s=goal s

def depth (k : Nat) : Forest.Mask := fun s => decide (s.length≤k)
theorem bound (k : Nat) : Request (depth k) := by
  refine ⟨by simp [depth],?_,k+1,?_⟩
  · intro a b h
    simp [depth] at h ⊢
    omega
  · intro a h
    simp [depth] at h
    omega

theorem cover (law : Service.Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (read : Reader n)
    (header : ∀ t, Path (Compile.machine v (Cycle.image p M u) w) t →
      ∀ s, read t s=Look.walk p s (Contract.input p w) t) :
    Settles (Compile.machine v (Cycle.image p M u) w) read
      (fun s => Forest.source M s (Contract.input p w)) := by
  intro k x h
  obtain ⟨l,r,j⟩ := Forest.shapes (bound k)
  obtain ⟨b,f,g⟩ := Forest.realize law p M u w l r
  obtain ⟨y,d,t⟩ := Diamond.confluence h f
  have safe := Markers.Guard.physical v _ _ f
  refine ⟨_,d,?_⟩
  intro z a s e
  have m : Forest.has (.fork l r) s=true := by rw [j];exact decide_eq_true e
  rw [header z (h.trans (d.trans a)),after law g safe (t.trans a) m,Forest.restrict,m]
  rfl

variable {read : Reader n} {goal : Bits → Option (Look.Label n)} {s₀ : Tree}
theorem tail (h : Settles s₀ read goal) (g : Path s₀ x) :
    Settles x read goal := fun k y f => h k y (g.trans f)

theorem eventual (h : Settles s₀ read goal) (k : Nat)
    {f : Nat → Tree} (p₀ : Path s₀ (f 0)) (co : Views.Cofinal f) :
    ∃ j, ∀ i, j≤i → ∀ s : Bits, s.length ≤ k → read (f i) s=goal s := by
  obtain ⟨y,p,g⟩ := h k _ p₀
  obtain ⟨j,d⟩ := co.2 y p
  exact ⟨j,fun i e => g _ (d.trans (Beacon.span co.1 e))⟩

theorem persistent (h : Settles s₀ read goal) (g : Path s₀ x)
    (s : Bits) (z : Option (Look.Label n)) :
    goal s=z ↔ ∃ y, Path x y ∧ ∀ t, Path y t → read t s=z := by
  constructor
  · intro e
    obtain ⟨a,p,k⟩ := h s.length _ g
    exact ⟨a,p,fun t f => (k t f s le_rfl).trans e⟩
  · rintro ⟨y,p,q⟩
    obtain ⟨a,d,b⟩ := h s.length _ (g.trans p)
    exact (b a (.nil _) s le_rfl).symm.trans (q a d)

theorem revisitable (h : Settles s₀ read goal) (g : Path s₀ x)
    (s : Bits) (z : Option (Look.Label n)) :
    goal s=z ↔ ∀ y, Path x y → ∃ t, Path y t ∧ read t s=z := by
  constructor
  · intro e y p
    obtain ⟨a,d,b⟩ := h s.length _ (g.trans p)
    exact ⟨a,d,(b a (.nil _) s le_rfl).trans e⟩
  · intro a
    obtain ⟨t,d,b⟩ := h s.length _ g
    obtain ⟨y,p,q⟩ := a _ d
    exact (b y p s le_rfl).symm.trans q

#print axioms Relay.Fibre.bound
#print axioms Relay.Fibre.cover
#print axioms Relay.Fibre.tail
#print axioms Relay.Fibre.eventual
#print axioms Relay.Fibre.persistent
#print axioms Relay.Fibre.revisitable
end Relay.Fibre
