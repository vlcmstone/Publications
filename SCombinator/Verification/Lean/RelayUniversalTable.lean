import RelayUniversal

namespace Relay.Universal
open Bare Compile
open Blocks (Version fee)
open Syntax (Bits code)
open Nat.Partrec (Code)
open Description (run universal)
open Parity (encoded)
open Character (Graph)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable {n : Nat}

def realizes (a : Bits → Tree) (f : Bits →. Bits) :=
  Graph a f ∧ ∀ x, JointGraph.Both (a x) (encoded f x) ∧
    Numeric.sync (a x) (encoded f x) ∧ Assembly.exactTime f x (a x)

def covers (T : Tape.TM n) (q : Fin n) :=
  ∀ (c : Code) (v : Version), realizes (seed v T q c) (run c)

theorem specialize (a : Bits → Tree) (h : realizes a universal) (c : Code) :
    realizes (fun x => a (feed c x)) (run c) := by
  have g : ∀ x, universal (feed c x) = run c x := Description.decompose c
  constructor
  · intro x y
    rw [← g]
    exact h.1 _ _
  · intro x
    have e := h.2 (feed c x)
    unfold Assembly.exactTime encoded at e ⊢
    rw [g] at e
    exact e

theorem sameTable (T : Tape.TM n) (q : Fin n) (h : covers T q) (f : Bits →. Bits) :
    Partrec f ↔ ∃ c : Code, ∀ v, realizes (seed v T q c) f := by
  constructor
  · intro a
    obtain ⟨c,e⟩ := (Description.characterize f).mp a
    exact ⟨c,fun v => e ▸ h c v⟩
  · rintro ⟨c,g⟩
    exact Character.converse _ ((encoder .relay T q).comp (.const c) .id).to_comp (g .relay).1

theorem oneVersion (T : Tape.TM n) (q : Fin n) (h : covers T q) (v : Version) (f : Bits →. Bits) :
    Partrec f ↔ ∃ c : Code, Graph (seed v T q c) f := by
  constructor
  · intro a
    obtain ⟨c,b⟩ := (sameTable T q h f).mp a
    exact ⟨c,(b v).1⟩
  · rintro ⟨c,g⟩
    exact Character.converse _ ((encoder v T q).comp (.const c) .id).to_comp g

def Fixed :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    covers T q ∧ (∀ f, Partrec f ↔ ∃ c : Code, ∀ v, realizes (seed v T q c) f) ∧
    (∀ v f, Partrec f ↔ ∃ c : Code, Graph (seed v T q c) f) ∧
    (∀ v, Primrec₂ (fun c x => code (seed v T q c x))) ∧
    ∀ v c x,
      let s := layout v n T q
      seed v T q c x=Context.fill (front v s c) (Context.place v x s.bottom) ∧
      SizeH.nodes (seed v T q c x)=SizeH.nodes (seed v T q c []) + fee v * 26 * x.length

theorem assemble (h : Assembly.Claim) : Fixed := by
  obtain ⟨n,T,q,u⟩ := (h universal).1.mp Description.computable
  have law : covers T q := fun c v => specialize _ (u v) c
  exact ⟨n,T,q,law,sameTable T q law,oneVersion T q law,fun v => encoder v T q,
    fun v c x => ⟨substitution v T q c x,variation v T q c x⟩⟩

#print axioms Relay.Universal.specialize
#print axioms Relay.Universal.sameTable
#print axioms Relay.Universal.oneVersion
#print axioms Relay.Universal.assemble
end Relay.Universal
