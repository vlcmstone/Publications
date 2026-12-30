import RelayCacheReport
import RelayTaggedSub

/- Soundness for all trees. Completeness for every tagged first-pair
   derivation. Both statements are independent of the child vectors. -/
namespace Relay.Cache
open Bare Bare.Tree Contract
open Question (DFA Cube)
open Tagged (Term Allowed Silent anchor tail History Find)
open Tagged.Term
open Early (Opened Clear Seek)
open Inverse (gate)
open Horizon (eval profile pick)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m k : Nat} {x y : Tree} {d : Term}
  {Q : DFA n m} {V : Tree → Cube n m} {A : Tree → Entry n m} {b : Message n m}

def probe (a : Entry n m) := a.offer
def later (A : Tree → Entry n m) (x : Tree) :=
  pick probe go 19 (profile extend A 19 (old x))

structure Consistent (Q : DFA n m) (V : Tree → Cube n m) (A : Tree → Entry n m) : Prop where
  reads : Reads A
  wait : ∀ x,Clear x → (A x).offer=later A x
  stop : ∀ x,¬Clear x → (A x).offer=report Q V x

theorem Consistent.sound (h : Consistent Q V A) (e : (A x).offer=some b) : Valid Q V x b := by
  suffices ∀ i x b,sizeOf x<i → (A x).offer=some b → Valid Q V x b from
    this _ _ _ (Nat.lt_succ_self _) e
  intro i
  induction i with
  | zero => intro x b j;omega
  | succ i ih =>
    intro x b j r
    by_cases c : Clear x
    · rw [h.wait x c] at r
      obtain ⟨k,t,p,_,g,q⟩ :=
        Horizon.selected h.reads.control (History.init (r:=x)) c r
      obtain ⟨a,u,w,rfl⟩ := (h.reads.transmit t b).mp q
      have m := (g.sub p).strict.smaller
      have z := (ih (anchor t) u (by omega) w).pass a
      obtain ⟨y,d,f⟩ := z
      refine ⟨y,g.seek ?_,f⟩
      rw [Tagged.boundary]
      exact d
    · rw [h.stop x c] at r
      exact ⟨_,.stop c,r⟩

theorem initialClear (e : History x k d) (p : 0<k) : Clear x := by
  induction e with
  | init => omega
  | @next k d t f a _ ih =>
    cases k with
    | zero => cases f;exact a
    | succ k => exact ih (by omega)

theorem Consistent.present (h : Consistent Q V A) (e : Find x y) :
    ∃ b,(A x).offer=some b := by
  induction e with
  | direct u =>
    rw [h.stop _ (Early.Ready.stop (.inr (.inl u)))]
    exact provided _ _ u
  | @resume x z d k p q e _ a _ ih =>
    obtain ⟨c,j⟩ := ih
    rw [h.wait _ (initialClear e p)]
    cases g : later A x with
    | some b => exact ⟨_,rfl⟩
    | none =>
      have u := (Horizon.missed h.reads.control g e p q).1
      have f := (h.reads.transmit d (deliver (tail d) c)).mpr ⟨a,c,j,rfl⟩
      change (eval extend A d).offer=none at u
      rw [f] at u
      contradiction

theorem Consistent.complete (h : Consistent Q V A) (e : Find x y) :
    (A x).offer=report Q V y := by
  obtain ⟨b,k⟩ := h.present e
  obtain ⟨z,s,j⟩ := h.sound k
  cases s.unique e.sound.1
  exact k.trans j.symm

theorem Consistent.fail (h : Consistent Q V A) (e : Seek x y)
    (u : Look.arms (Look.scan y).2=none) : (A x).offer=none := by
  cases g : (A x).offer with
  | none => rfl
  | some b =>
    obtain ⟨z,s,j⟩ := h.sound g
    cases s.unique e
    obtain ⟨a,b,t⟩ := flagged j
    rw [u] at t
    contradiction

#print axioms Relay.Cache.Consistent.sound
#print axioms Relay.Cache.initialClear
#print axioms Relay.Cache.Consistent.present
#print axioms Relay.Cache.Consistent.complete
#print axioms Relay.Cache.Consistent.fail
end Relay.Cache
