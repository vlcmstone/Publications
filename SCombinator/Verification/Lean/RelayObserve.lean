import RelayStream

/- Total evaluator of a bounded prefix. Its code agrees with the physical
   observations on every finite S tree, including stuck and off-image terms. -/
namespace Relay.Observe
open Bare Bare.Tree Growth
open Syntax (Bits code parse parsePrim parseCode headPrim headCode)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def count := parse 1 Nat.add
theorem countPrim : Primrec count := parsePrim 1 Nat.add Primrec.nat_add
theorem countCode (a : Tree) : count (code a) = leaves a := by
  rw [count,parseCode]
  induction a with
  | S => rfl
  | app a b ih jh => rw [Syntax.fold,ih,jh]; rfl

def increment (a b : Bits) := Delta.bit (count b - count a)
theorem incPrim : Primrec₂ increment :=
  (Primrec.eq.comp (Primrec.nat_mod.comp
    (Primrec.nat_sub.comp (countPrim.comp .snd) (countPrim.comp .fst)) (.const 2))
    (.const 1)).decide

abbrev Tape := Bits × Bits
def tick (s : Tape) : Tape := Option.casesOn (Syntax.head s.1) s
  (fun t => (t,s.2 ++ [increment s.1 t]))
theorem tickPrim : Primrec tick :=
  Primrec.option_casesOn (g:=fun (s : Tape) t => (t,s.2 ++ [increment s.1 t]))
    (headPrim.comp .fst) .id
    (Primrec.snd.pair (Primrec.list_concat.comp (Primrec.snd.comp .fst)
      (incPrim.comp (Primrec.fst.comp .fst) .snd))).to₂

def scan (s : Tape) (n : Nat) :=
  Nat.rec (motive:=fun _ => Tape) s (fun _ q => tick q) n
theorem scanPrim : Primrec₂ scan :=
  Primrec.nat_rec (g:=fun (_ : Tape) (p : Nat × Tape) => tick p.2)
    Primrec.id (tickPrim.comp (Primrec.snd.comp .snd)).to₂
theorem scanNext (s : Tape) (n : Nat) : scan s (n+1)=scan (tick s) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg tick ih

theorem stuck (a : Tree) (e : H a = none) (n : Nat) (w : Bits) :
    scan (code a,w) n = (code a,w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scanNext,show tick (code a,w)=(code a,w) by simp [tick,headCode,e],ih]

theorem physical (a : Tree) (n : Nat) (w : Bits) :
    (scan (code a,w) n).2 = w ++ Witness.sample a n := by
  induction n generalizing a w with
  | zero => simp [scan,Witness.sample]
  | succ n ih =>
    rw [Witness.sample]
    cases e : H a with
    | none => rw [stuck _ e]; simp
    | some b =>
      have h : tick (code a,w) = (code b,w++[Delta.inc a b]) := by
        simp [tick,headCode,e,increment,countCode,Delta.inc]
      rw [scanNext,h,ih]
      simp

def bits (s : Bits) (n : Nat) := (scan (s,[]) n).2
theorem bitsPrim : Primrec₂ bits :=
  Primrec.snd.comp (scanPrim.comp (Primrec.fst.pair (.const [])) .snd)
theorem bitsCode (a : Tree) (n : Nat) : bits (code a) n = Witness.sample a n :=
  physical a n []

#print axioms Relay.Observe.countCode
#print axioms Relay.Observe.tickPrim
#print axioms Relay.Observe.stuck
#print axioms Relay.Observe.physical
#print axioms Relay.Observe.bitsPrim
#print axioms Relay.Observe.bitsCode
end Relay.Observe
