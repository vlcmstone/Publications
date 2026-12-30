import RelayJointGraph
import RelayDelta

/- The physical evolution has no last step. Validation refers to the
   unique flat transition out of a state, before the contraction. -/
namespace Relay.Total
open Bare Growth JointGraph
open LeftmostH (ar iter L)
open Standard (Words)
variable {a t u : Tree} {r : Words → Prop} {i : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem active (g : Both a r) (v : orbit a i = some t) : 3 ≤ ar t := by
  have before : ∀ {j z}, i < j → orbit a j = some z → 3 ≤ ar t := by
    intro j z k f
    obtain ⟨_,u,_⟩ := Once.later v k f
    apply Nat.le_of_not_gt
    intro h
    rw [(LeftmostH.inactive t h).1] at u
    contradiction
  by_cases d : ∃ w, r w
  · obtain ⟨w,h⟩ := d
    obtain ⟨j,z,e,_,_,on,_⟩ := (BinaryLift.first g.1 w).2.2.mp h
    rcases Nat.lt_trichotomy i j with k|k|k
    · exact before k e
    · subst j
      rw [v] at e
      cases e
      exact Beacon.high on
    · obtain ⟨_,s,f⟩ := Once.later e k v
      exact Beacon.high (((g.2 w).2.2.2.1 z t (Free.path e) on
        (.more (Free.headStep s) f)).1)
  · obtain ⟨j,z,k,f,b⟩ := g.1.divergence d i
    exact before k ((LeftmostH.atTime _ _ _ b).mpr f.base.endAt)

theorem evolve (g : Both a r) (i : Nat) :
    ∃ t u, orbit a i = some t ∧ iter a i = some t ∧
      H t = some u ∧ L t = some u ∧ leaves u - leaves t = leaves (third t) - 1 := by
  have every (k : Nat) : ∃ t, orbit a k = some t := by
    induction k with
    | zero => exact ⟨a,rfl⟩
    | succ k ih =>
      obtain ⟨t,e⟩ := ih
      obtain ⟨u,h,_⟩ := LeftmostH.active t (active g e)
      exact ⟨u,by rw [orbit,e]; exact h⟩
  obtain ⟨t,e⟩ := every i
  have k := active g e
  obtain ⟨u,h,l⟩ := LeftmostH.active t k
  exact ⟨t,u,e,(LeftmostH.atTime a i t k).mp e,h,l,Delta.head h⟩

def Occurs (a : Tree) :=
  ∃ (i : Nat) (t u : Tree), orbit a i = some t ∧ H t = some u ∧ leaves u = leaves t

theorem flat (e : H t = some u) : BareEvent.flat t ↔ leaves u = leaves t := by
  have h := Growth.nodes t
  have k := Growth.nodes u
  constructor
  · rintro ⟨v,f,p⟩
    rw [e] at f
    cases f
    omega
  · exact fun p => ⟨u,e,by omega⟩

theorem occurs (g : Both a r) : Occurs a ↔ ∃ w, r w := by
  constructor
  · rintro ⟨_,t,u,e,h,k⟩
    have p := Free.path e
    have z := ((g.2 []).2.2.2.2.1 t p).2 ((flat h).mpr k)
    exact ⟨_,(g.2 (Interfaces.stream t)).2.2.1.mpr ⟨t,p,z,rfl⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨i,t,e,_,k,_⟩ := (BinaryLift.first g.1 w).2.2.mp h
    obtain ⟨u,d,_⟩ := LeftmostH.active t (active g e)
    exact ⟨i,t,u,e,d,(flat d).mp k⟩

theorem distinct (g : Both a r) {j : Nat} {s v}
    (e : orbit a i = some t) (h : H t = some u) (k : leaves u = leaves t)
    (f : orbit a j = some s) (b : H s = some v) (q : leaves v = leaves s) :
    i=j ∧ t=s :=
  BinaryLift.once g.1 e ((BareEvent.sizeSignal t).mp ((flat h).mpr k))
    f ((BareEvent.sizeSignal s).mp ((flat b).mpr q))

theorem growing (g : Both a r) (d : ¬∃ w, r w) (i : Nat) :
    ∃ t u, orbit a i = some t ∧ iter a i = some t ∧ H t = some u ∧ L t = some u ∧
      leaves t < leaves u ∧ ¬Beacon.On t := by
  obtain ⟨t,u,e,f,h,l,_⟩ := evolve g i
  have m := Delta.monotone (Free.headStep h)
  have no : leaves u ≠ leaves t := fun k => d ((occurs g).mp ⟨i,t,u,e,h,k⟩)
  exact ⟨t,u,e,f,h,l,by omega,((silent g d).2 t (Free.path e)).1⟩

#print axioms Relay.Total.active
#print axioms Relay.Total.evolve
#print axioms Relay.Total.flat
#print axioms Relay.Total.occurs
#print axioms Relay.Total.distinct
#print axioms Relay.Total.growing
end Relay.Total
