import RelayStream
import RelayViews

/- Structural observation after arbitrary free steps. Only the original
   H clock feeds the numeric reader. No fairness is inferred from freedom. -/
namespace Relay.Residual
open Bare Beacon Free JointGraph Numeric
open Interfaces (stream)
variable {a t u : Tree} {R : Words → Prop} {w : Words}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Offered (t : Tree) (w : Words) (n : Nat) :=
  ∃ k z, k≤n ∧ orbit t k=some z ∧ On z ∧ stream z=w

def Uniform (a : Tree) (w : Words) (n : Nat) :=
  ∀ t, Path a t → Offered t w n

/-- Each paid interval starts with one head step and may include other
    contractions. Before the interval any free prefix is allowed. -/
def Paid : Nat → Tree → Tree → Prop
  | 0,t,u => Path t u
  | n+1,t,u => ∃ v z, Path t v ∧ Progress v z ∧ Paid n z u

theorem enough (g : Both a R) {n : Nat} (p : Path a t) (h : Within t n)
    (k : Paid n t u) : On u := by
  induction n generalizing t with
  | zero =>
    obtain ⟨i,z,e,run,o⟩ := delay (BinaryLift.cert g.1) p h (show Path t u from k)
    obtain rfl : i=0 := by omega
    simp [orbit] at run
    exact run.symm ▸ o
  | succ n ih =>
    obtain ⟨v,z,e,l,b⟩ := k
    have d := BinaryLift.cert g.1
    have f := gain d (p.trans e) (delay d p h e) l
    obtain ⟨s,o,r⟩ := l
    exact ih ((p.trans e).trans (.more (headStep o) r)) f b

theorem path {n : Nat} (p : Paid n t u) : Path t u := by
  induction n generalizing t with
  | zero => exact p
  | succ n ih =>
    obtain ⟨_,_,e,⟨_,h,r⟩,k⟩ := p
    exact e.trans (.more (headStep h) (r.trans (ih k)))

theorem identify (g : Both a R) (r : R w) (p : Path a t) (o : On t) : stream t=w :=
  BinaryLift.unique g.1 ((g.2 (stream t)).2.2.1.mpr ⟨t,p,o,rfl⟩) r

theorem sharp (g : Both a R) (s : sync a R) (r : R w) :
    ∃ j, timed a w j ∧ Uniform a w j ∧ (∀ n, Uniform a w n → j≤n) ∧
       ∀ u, Paid j a u → On u ∧ stream u=w := by
  obtain ⟨j,t,e,_,flat,o,_,m⟩ := Parity.matched g s r
  have within : Within a j := ⟨j,t,Nat.le_refl _,e,o⟩
  refine ⟨j,m,?_,?_,?_⟩
  · intro z p
    obtain ⟨i,y,k,f,b⟩ := delay (BinaryLift.cert g.1) (.nil _) within p
    exact ⟨i,y,k,f,b,identify g r (p.trans (Free.path f)) b⟩
  · intro n h
    obtain ⟨i,y,k,f,b,_⟩ := h a (.nil _)
    obtain ⟨_,_,_,_,_,_,_,early,only⟩ := (BinaryLift.first g.1 w).2.2.mp r
    obtain ⟨rfl,rfl⟩ := only j t (.inl e) flat
    exact Nat.le_trans (Nat.le_of_not_gt fun x => early _ x y (.inl f) b) k
  · intro u h
    have b := enough g (.nil _) within h
    exact ⟨b,identify g r (Relay.Residual.path h) b⟩

theorem cofinal (g : Both a R) (f : Nat → Tree) (e : f 0=a) (p : Views.Cofinal f) :
    R w ↔ ∃ j, ∀ k, j≤k → On (f k) ∧ stream (f k)=w := by
  have first (j) : Path a (f j) := by rw [← e]; exact span p.1 (Nat.zero_le _)
  constructor
  · intro r
    obtain ⟨z,h,b,_⟩ := (g.2 w).2.2.1.mp r
    obtain ⟨i,q⟩ := p.2 z (by rw [e]; exact h)
    refine ⟨i,fun k l => ?_⟩
    have c := (persist (BinaryLift.cert g.1) h b (q.trans (span p.1 l))).1
    exact ⟨c,identify g r (first _) c⟩
  · rintro ⟨i,d⟩
    exact (g.2 w).2.2.1.mpr ⟨_,first i,d _ (Nat.le_refl i)⟩

open Compile
theorem physical (v : Blocks.Version) {n : Nat} (T : Tape.TM n) (q : Fin n)
    (x : Words) (h : LogProof.Result T (Contract.input q x) w) :
    let b := machine v (rom T q) x
    (∃ j, timed b w j ∧ Uniform b w j ∧ (∀ k, Uniform b w k → j≤k) ∧
       ∀ z, Paid j b z → On z ∧ stream z=w) ∧
    ∀ f : Nat → Tree, f 0=b → Views.Cofinal f →
      ∃ j, ∀ k, j≤k → On (f k) ∧ stream (f k)=w := by
  obtain ⟨g,s⟩ := Parity.tape v T q x (R:=LogProof.Result T (Contract.input q x))
    (fun _ => Iff.rfl)
  exact ⟨sharp g s h,fun f e p => (cofinal g f e p).mp h⟩

#print axioms Relay.Residual.physical
#print axioms Relay.Residual.enough
#print axioms Relay.Residual.path
#print axioms Relay.Residual.sharp
#print axioms Relay.Residual.cofinal
end Relay.Residual
