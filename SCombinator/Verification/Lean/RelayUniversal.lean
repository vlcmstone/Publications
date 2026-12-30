import RelayInterpreter
import RelayAssembly

/- One binary table fixed before the code, version and word. The code
   occurs only in a fixed prefix of the list of contexts. -/
namespace Relay.Universal
open Bare Compile
open Blocks (Version fee)
open Syntax (Bits code)
open Nat.Partrec (Code)
open Description (packet body run universal)
open Context (place fill jacket insert)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable {n : Nat}

def feed (c : Code) (x : Bits) := packet (body c) x

theorem feedPrim : Primrec₂ feed := Description.packetPrim.comp (Description.bodyPrim.comp .fst) .snd

theorem length (c : Code) (x : Bits) :
    (feed c x).length = 2*(Encodable.encode c + 1).log2 + 1 + x.length := by
  rw [feed,Description.cost,Description.width]

theorem separated {c d : Code} {x y : Bits} (e : feed c x=feed d y) : c=d ∧ x=y := by
  obtain ⟨a,b⟩ := Description.injective e
  exact ⟨by rw [← Description.recover c,← Description.recover d,a],b⟩

def seed (v : Version) (T : Tape.TM n) (q : Fin n) (c : Code) (x : Bits) :=
  Assembly.seed v T q (feed c x)

theorem encoder (v : Version) (T : Tape.TM n) (q : Fin n) :
    Primrec₂ (fun c x => code (seed v T q c x)) :=
  (Assembly.literal v T q).1.comp feedPrim

def front (v : Version) (f : Input.Static) (c : Code) :=
  jacket v f ++ (feed c []).flatMap (insert v)

theorem append (v : Version) (w x : Bits) (a : Tree) :
    place v (w++x) a = fill (w.flatMap (insert v)) (place v x a) := by
  induction w with
  | nil => rfl
  | cons b w h =>
    rw [List.cons_append,List.flatMap_cons,Context.composition,← h]
    rfl

theorem substitution (v : Version) (T : Tape.TM n) (q : Fin n) (c : Code) (x : Bits) :
    let s := layout v n T q
    seed v T q c x = fill (front v s c) (place v x s.bottom) := by
  have h : feed c x=feed c []++x := by simp [feed,packet]
  dsimp only
  rw [seed,((Assembly.literal v T q).2 (feed c x)).1,h,append,front,Context.composition]

theorem size (v : Version) (T : Tape.TM n) (q : Fin n) (c : Code) (x : Bits) :
    SizeH.nodes (seed v T q c x) = SizeH.nodes (Blocks.seed v (layout v n T q) []) +
      fee v * (26 * (2*(Encodable.encode c+1).log2 + x.length + 3)) := by
  rw [seed,((Assembly.literal v T q).2 (feed c x)).2,length]
  rw [show 2*(Encodable.encode c+1).log2 + 1 + x.length + 2 =
    2*(Encodable.encode c+1).log2 + x.length + 3 by omega]

theorem variation (v : Version) (T : Tape.TM n) (q : Fin n) (c : Code) (x : Bits) :
    SizeH.nodes (seed v T q c x) = SizeH.nodes (seed v T q c []) + fee v * 26 * x.length := by
  rw [size,size,List.length_nil]
  rw [show 2*(Encodable.encode c+1).log2 + x.length + 3 =
    2*(Encodable.encode c+1).log2 + 0 + 3 + x.length by omega, Nat.mul_add,
    Nat.mul_add,← Nat.mul_assoc (fee v) 26 x.length, Nat.add_assoc]
  exact (Nat.add_assoc _ _ _).symm

#print axioms Relay.Universal.feedPrim
#print axioms Relay.Universal.length
#print axioms Relay.Universal.separated
#print axioms Relay.Universal.encoder
#print axioms Relay.Universal.append
#print axioms Relay.Universal.substitution
#print axioms Relay.Universal.size
#print axioms Relay.Universal.variation
end Relay.Universal
