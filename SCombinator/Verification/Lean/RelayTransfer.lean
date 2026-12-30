import RelayBlocks
import RelayStandard

namespace Relay.Transfer
open Bare Blocks Standard
open Input (Static raw)
noncomputable section
set_option maxHeartbeats 1500000
local notation "lit" => LinearBridge.literal

def Realizes (v : Version) (compile : Layout) : Prop :=
  ∀ n T q x, Nonempty (Refine.Realization (Blocks.core v (compile n T q) x) (Blocks.init T q x))
def SimulatesWith (v : Version) (compile : Layout) : Prop :=
  ∀ n T q x, BinaryLift.Source (Blocks.core v (compile n T q) x)
    (LogProof.Result T (Contract.input q x))
theorem original (c : Layout) : SimulatesWith .relay c ↔ Standard.Simulates c := Iff.rfl

variable {v : Version} {c : Layout}
theorem transfer (h : Realizes v c) : SimulatesWith v c := by
  intro n T q x
  obtain ⟨env⟩ := h n T q x
  exact Refine.source q (twin T) (trailer q) x env

theorem relay (h : Realizes .relay c) : Standard.Simulates c := transfer h

theorem seeded (h : SimulatesWith v c) (n) (T : Tape.TM n) (q : Fin n) (x : Words) :
    BinaryLift.Source (Blocks.seed v (c n T q) x) (LogProof.Result T (Contract.input q x)) :=
  Boot.source (h n T q x)
theorem transport (h : SimulatesWith v c) (n) (T : Tape.TM n) (q : Fin n) (x w : Words) :
    LogProof.Result T (Contract.input q x) w ↔
      Beacon.Answer orbit (Blocks.seed v (c n T q) x) w :=
  (BinaryLift.functional (seeded h n T q x) w).1

def tree (v : Version) (s : Static) (x : Words) := Blocks.seed v s (Standard.input x)
theorem treePrim (v : Version) (s : Static) : Primrec (fun x => Syntax.code (tree v s x)) :=
  (Blocks.encoder v s).comp (Input.primRaw.comp LinearBridge.primLiteral)
theorem size (v : Version) (s : Static) (x : Words) :
    SizeH.nodes (tree v s x) =
    SizeH.nodes (Blocks.seed v s []) + fee v * (26 * (x.length + 2)) := by
  have e : ∀ l, (raw l).length = 2*l.length := by
    intro l
    unfold raw
    induction l <;> simp [*]
    omega
  unfold tree Standard.input
  rw [Blocks.size,e,← LinearBridge.substitution,LinearBridge.linear]
  rw [show 2*(13*(x.length+2))=26*(x.length+2) by omega]

def graph (v : Version) (s : Static) (f : Words →. Words) :=
  ∀ x w, Beacon.Answer orbit (tree v s x) w ↔ ∃ z, z ∈ f x ∧ w=lit z
def implements (v : Version) (c : Layout) (f : Words →. Words) :=
  ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), graph v (c n T q) f
theorem recover (v : Version) (s : Static) {f : Words →. Words} (g : graph v s f) :
    Partrec f := by
  apply Syntax.decoded (tree v s) out (treePrim v s).to_comp outPrim.to_comp
  intro x y
  constructor
  · intro j
    exact ⟨lit y,(g x _).mpr ⟨y,j,rfl⟩,recoverWord _⟩
  · rintro ⟨w,j,rfl⟩
    obtain ⟨z,k,rfl⟩ := (g x w).mp j
    rw [recoverWord]
    exact k

theorem equivalence (h : SimulatesWith v c) (f : Words →. Words) :
    Partrec f ↔ implements v c f := by
  constructor
  · intro g
    obtain ⟨n,q,M,w⟩ := LinearBridge.linearPost g
    refine ⟨n+n,PostBridge.compile M,PostBridge.base q,fun x z => ?_⟩
    exact (transport h _ _ _ (Standard.input x) z).symm.trans
      ((Input.bridge M q (lit x) z).symm.trans (w x z))
  · rintro ⟨n,T,q,g⟩
    exact recover v _ g

theorem balanced (h : Realizes .balanced c) (f : Words →. Words) :
    Partrec f ↔ implements .balanced c f := equivalence (transfer h) f
end
#print axioms Relay.Transfer.original
#print axioms Relay.Transfer.transfer
#print axioms Relay.Transfer.relay
#print axioms Relay.Transfer.seeded
#print axioms Relay.Transfer.transport
#print axioms Relay.Transfer.treePrim
#print axioms Relay.Transfer.size
#print axioms Relay.Transfer.recover
#print axioms Relay.Transfer.equivalence
#print axioms Relay.Transfer.balanced
end Relay.Transfer
