import RelayGraph
import RelayBoot

namespace Relay.Refine
open Bare Relay.Cycle
open Beacon (Goal Answer On)
open Decision (St)
open Search (Bits)
open ROM (Machine)
variable {n : Nat} {s t : St} {u : Tree}

/-- Static relation must describe the entire concrete term, including all
    existing suffixes. Each successful turn requires a positive number of steps. -/
structure Realization (root : Tree) (initialState : St) where
  rep : St → Tree → Prop
  init : ∃ k v, Beacon.Trace k root v ∧ rep initialState v
  active : ∀ a x, rep a x → 3 ≤ LeftmostH.ar x
  move : ∀ a b x, rep a x → Turn false a b → b.p = .scan →
    ∃ k y, 0<k ∧ Beacon.Trace k x y ∧ rep b y
  stop : ∀ a b x, rep a x → Turn false a b → b.p = .stop → Goal x b.out

theorem prepend {k u v w} (p : Beacon.Trace k u v) (g : Goal v w) : Goal u w := by
  obtain ⟨j,l,n,h⟩ := g
  exact ⟨_,l,n,p.comp h⟩
theorem fromScan {i : Bool} (p : Turn i s t) : s.p = .scan := by
  obtain ⟨_,_,_,a,_⟩ := p
  cases a <;> rfl
theorem firstScan {k} (p : Turns k s t) (e : t.p = .scan) : s.p = .scan := by
  cases p with
  | nil => exact e
  | step a _ => exact fromScan a

variable {a : St} (r : Realization u a)
theorem realize {x w} (e : r.rep s x) (h : Report s w) : Goal x w := by
  induction h generalizing x with
  | halt p d => exact r.stop _ _ _ e p d
  | cont p d _ ih =>
    obtain ⟨_,_,_,b,k⟩ := r.move _ _ _ e p d
    exact prepend b (ih k)
theorem follow {x k} (e : r.rep s x) (h : Turns k s t) (b : t.p = .scan) :
    ∃ j y, k ≤ j ∧ Beacon.Trace j x y ∧ r.rep t y := by
  induction h generalizing x with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,e⟩
  | step p g ih =>
    obtain ⟨i,z,d,v,f⟩ := r.move _ _ _ e p (firstScan g b)
    obtain ⟨j,y,l,m,h⟩ := ih f b
    exact ⟨i+j,y,by omega,v.comp m,h⟩

theorem source (p : Fin n) (T : Machine n) (trailer x : Bits)
    (env : Realization u (launch p T trailer x)) :
    BinaryLift.Source u (LogProof.Result (T false) (Contract.input p x)) := by
  obtain ⟨k,v,e,g⟩ := env.init
  constructor
  · intro w h
    exact prepend e (realize env g ((Cycle.graph p T trailer x w).mp h))
  · intro h i
    obtain ⟨t,z,l⟩ := Cycle.productive p T trailer x h (i+1)
    obtain ⟨j,y,f,d,b⟩ := follow env g z l
    exact ⟨k+j,y,by omega,e.comp d,env.active _ _ b⟩

theorem root (p : Fin n) (T : Machine n) (trailer x : Bits) (program bank : Tree)
    (env : Realization (BinaryShell.core program bank) (launch p T trailer x)) (w : Bits) :
    let a := Boot.seed program bank
    let R := LogProof.Result (T false) (Contract.input p x)
    (R w ↔ Answer orbit a w) ∧ (R w ↔ Answer LeftmostH.iter a w) ∧
    (R w ↔ ∃ t, Free.Path a t ∧ On t ∧ Interfaces.stream t=w) ∧
    (∀ t z, Free.Path a t → On t → Free.Path t z →
      On z ∧ Interfaces.stream z=Interfaces.stream t ∧ R (Interfaces.stream t)) :=
  BinaryLift.functional (Boot.source (source p T trailer x env)) w

#print axioms Relay.Refine.prepend
#print axioms Relay.Refine.realize
#print axioms Relay.Refine.follow
#print axioms Relay.Refine.source
#print axioms Relay.Refine.root
end Relay.Refine
