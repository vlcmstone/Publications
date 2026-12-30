import RelayTypedWidth
import RelayUniversalTable

/- The same binary table implements all input and output types.
   Invalid representatives are never needed in the reverse implication.
   Exactness quantifies over *every* terminal word, even ill-formed ones. -/
namespace Relay.Typed
open Nat.Partrec (Code)
open Syntax (Bits code)
open Blocks (Version fee)
open Encodable (encode)
open Universal (seed covers)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {n : ℕ} {T : Tape.TM n} {q : Fin n}

def send (x : α) := digits (encode x)
theorem sendPrim : Primrec (send (α:=α)) := writePrim.comp Primrec.encode
theorem undo (x : α) : value (send x)=encode x := left _
theorem separate {x y : α} (e : send x=send y) : x=y := by
  apply Encodable.encode_injective
  rw [← undo x,← undo y,e]

def term (v : Version) (T : Tape.TM n) (q : Fin n) (c : Code) (x : α) :=
  seed v T q (adapt c) (send x)

theorem joint (v : Version) (T : Tape.TM n) (q : Fin n) :
    Primrec₂ (fun c (x : α) => code (term v T q c x)) :=
  (Universal.encoder v T q).comp (syntactic.comp .fst) (sendPrim.comp .snd)

theorem cost (v : Version) (T : Tape.TM n) (q : Fin n) (c : Code) (x : α) :
    SizeH.nodes (term v T q c x) =
    SizeH.nodes (Blocks.seed v (Compile.layout v n T q) []) +
      fee v * (26 * (2*span (adapt c) + (encode x + 1).log2 + 3)) := by
  rw [term,Universal.size,send,width]
  rfl

noncomputable section
def represented (f : α →. β) (x : α) := (f x).map send
def valid (c : Code) (f : α →. β) : Prop :=
  ∀ x, Code.eval c (encode x)=(f x).map encode

theorem choose {f : α →. β} (h : Partrec f) : ∃ c, valid c f := by
  let g : ℕ →. ℕ := fun k =>
    Part.bind (Encodable.decode (α:=α) k) (fun u => (f u).map encode)
  have p : Nat.Partrec g := h
  obtain ⟨c,e⟩ := Code.exists_code.mp p
  refine ⟨c,fun x => ?_⟩
  rw [e]
  simp [g,Encodable.encodek]

theorem cancel {f : α →. β} (h : Partrec (represented f)) : Partrec f := by
  apply Partrec.map_encode_iff.mp
  apply (h.map (g:=fun (_ : α) (w : Bits) => value w)
    (readPrim.to_comp.comp Computable.snd).to₂).of_eq
  intro x
  rw [represented,Part.map_map]
  exact congrArg (fun j => (f x).map j) (funext undo)

theorem execute {c : Code} {f : α →. β} (a : valid c f) (x : α) :
    Description.run (adapt c) (send x)=represented f x := by
  rw [send,run,a,Part.map_map]
  rfl

theorem graph (h : covers T q) {c : Code} {f : α →. β} (a : valid c f)
    (v : Version) : Character.Graph (term v T q c) (represented f) := by
  intro x w
  rw [← execute a x]
  exact (h (adapt c) v).1 (send x) w

theorem converse {f : α →. β} {c : Code} {v : Version}
    (h : Character.Graph (term v T q c) (represented f)) : Partrec f :=
  cancel (Character.converse _ ((joint v T q).comp (.const c) .id).to_comp h)

theorem iffPartrec (h : covers T q) (f : α →. β) (v : Version) :
    Partrec f ↔ ∃ c, Character.Graph (term v T q c) (represented f) := by
  constructor
  · intro p
    obtain ⟨c,a⟩ := choose p
    exact ⟨c,graph h a v⟩
  · rintro ⟨_,g⟩
    exact converse g

end
#print axioms Relay.Typed.sendPrim
#print axioms Relay.Typed.undo
#print axioms Relay.Typed.separate
#print axioms Relay.Typed.joint
#print axioms Relay.Typed.cost
#print axioms Relay.Typed.choose
#print axioms Relay.Typed.cancel
#print axioms Relay.Typed.execute
#print axioms Relay.Typed.graph
#print axioms Relay.Typed.converse
#print axioms Relay.Typed.iffPartrec
end Relay.Typed
