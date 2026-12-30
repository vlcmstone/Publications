import RelayInput
import RelayRefine

namespace Relay.Blocks
open Bare Bare.Tree Input Syntax
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
inductive Version where
  | relay | balanced
  deriving DecidableEq

def compact (b : Bool) : List Tree :=
  bif b then
    [op A [op B [G,B]]] ++ List.replicate 4 A ++
    [op A [op B [op B [B]],G,op A [A]]] ++ List.replicate 4 A
  else
    [op B [op B [B],G,A]] ++ List.replicate 3 A ++
    [op A [op A [op B [B]],G,A]] ++ List.replicate 5 A

def digit : Version → Bool → List Tree
  | .relay => letters
  | .balanced => compact
def fee : Version → Nat
  | .relay => 912
  | .balanced => 648
def body (v : Version) (c : Static) (x : Bits) :=
  load (c.bank ++ x.flatMap (digit v)) c.bottom
def seed (v : Version) (c : Static) (x : Bits) :=
  Boot.seed c.program (body v c x)
def core (v : Version) (c : Static) (x : Bits) :=
  BinaryShell.core c.program (body v c x)
def slice (v : Version) (b : Bool) := (digit v b).flatMap chunk

theorem relay (c : Static) (x : Bits) : seed .relay c x = Input.seed c x := rfl
theorem width (v : Version) (b : Bool) :
    (digit v b).length = (match v with | .relay => 12 | .balanced => 10) := by
  cases v <;> cases b <;> decide
theorem charge (v : Version) (b : Bool) : (slice v b).length = fee v := by
  cases v with
  | relay => exact blockSize b
  | balanced => rw [slice,chargeEq]; cases b <;> decide
theorem substitution (v : Version) (c : Static) (x : Bits) :
    code (seed v c x) = Input.intro c ++ x.flatMap (slice v) ++ code c.bottom := by
  have t : (x.flatMap (digit v)).flatMap chunk = x.flatMap (slice v) := by
    induction x <;> simp [*,slice]
  rw [seed,seedCode,body,loadCode,List.flatMap_append,t,Input.intro]
  simp only [List.append_assoc]
theorem encoder (v : Version) (c : Static) : Primrec (fun x => code (seed v c x)) :=
  (Primrec.list_append.comp
    (Primrec.list_append.comp (.const (Input.intro c))
      (Primrec.list_flatMap (g:=fun (_ : Bits) b => slice v b)
        Primrec.id ((Primrec.dom_bool (slice v)).comp Primrec.snd).to₂))
    (.const (code c.bottom))).of_eq (fun x => (substitution v c x).symm)
theorem cost (v : Version) (x : Bits) :
    (x.flatMap (slice v)).length = fee v*x.length := by
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [List.flatMap_cons,List.length_append,charge,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
theorem size (v : Version) (c : Static) (x : Bits) :
    SizeH.nodes (seed v c x) = SizeH.nodes (seed v c []) + fee v*x.length := by
  rw [← lengthCode,← lengthCode,substitution,substitution]
  simp only [List.length_append,cost,List.length_nil,Nat.mul_zero]
  omega

variable {n : Nat}
def twin (T : Tape.TM n) : ROM.Machine n := fun _ => T
def trailer (q : Fin n) : Bits :=
  let w := max 1 (ROM.little (n-1)).length
  let digits := ROM.little q.val
  List.replicate (w-digits.length) false ++ digits.reverse
def init (T : Tape.TM n) (q : Fin n) (x : Bits) :=
  Cycle.launch q (twin T) (trailer q) x
theorem start (T : Tape.TM n) (q : Fin n) (x : Bits) :
    init T q x = Decision.atRow .scan [] x [] [] (Cycle.image q (twin T) (trailer q)) [] :=
  rfl

#print axioms Relay.Blocks.relay
#print axioms Relay.Blocks.width
#print axioms Relay.Blocks.charge
#print axioms Relay.Blocks.substitution
#print axioms Relay.Blocks.encoder
#print axioms Relay.Blocks.size
#print axioms Relay.Blocks.start
end Relay.Blocks
