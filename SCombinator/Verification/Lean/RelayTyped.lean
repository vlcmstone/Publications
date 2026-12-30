import RelayInterpreter

/- Adapt a supplied Nat.Partrec.Code to the existing binary interpreter.
   The adapter is built from fixed constructors, with one occurrence of c. -/
namespace Relay.Typed
open Nat.Partrec (Code)
open Syntax (Bits)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
def core : Code := .prec .zero (.comp .left .right)
def previous : Code := Code.curry core 0
def adapt (c : Code) : Code := .comp .succ (.comp c previous)
theorem syntactic : Primrec adapt :=
  Code.primrec₂_comp.comp (.const Code.succ) (Code.primrec₂_comp.comp .id (.const previous))

theorem predecessor (n : ℕ) : Code.eval core (Nat.pair 0 n)=Part.some (n-1) := by
  induction n with
  | zero => rw [core,Code.eval_prec_zero]; rfl
  | succ n ih =>
    unfold core at ih ⊢
    rw [Code.eval_prec_succ,ih]
    simp [Code.eval,Part.bind_eq_bind]
    change (Part.some (Nat.pair n (n-1))).bind (fun j => Part.some (Nat.unpair j).1) = _
    rw [Part.bind_some,Nat.unpair_pair]

theorem adapted (c : Code) (n : ℕ) :
    Code.eval (adapt c) (n+1)=(Code.eval c n).map Nat.succ := by
  have p : Code.eval previous (n+1)=Part.some n := by
    rw [previous,Code.eval_curry,predecessor,Nat.add_sub_cancel]
  change ((Code.eval previous (n+1)).bind (fun i => Code.eval c i)).bind (fun j => Part.some (Nat.succ j))=_
  rw [p,Part.bind_some]
  exact Part.bind_some_eq_map Nat.succ (Code.eval c n)

def digits (n : ℕ) := Sentinel.read (n+1)
def value (w : Bits) := Sentinel.encode w - 1
theorem slow (n : ℕ) : Sentinel.slow (n+1)=digits n := by
  obtain ⟨w,e⟩ := Description.positive (n+1) (by omega)
  rw [digits,← e,Sentinel.slowInverse,Sentinel.inverse]
theorem recover (n : ℕ) : Sentinel.encode (digits n)=n+1 := by
  obtain ⟨w,e⟩ := Description.positive (n+1) (by omega)
  rw [digits,← e,Sentinel.inverse]
theorem left (n : ℕ) : value (digits n)=n := by rw [value,recover,Nat.add_sub_cancel]
theorem right (w : Bits) : digits (value w)=w := by
  have a : 0<Sentinel.encode w := Sentinel.pos _
  rw [digits,value,Nat.sub_add_cancel a,Sentinel.inverse]
theorem width (n : ℕ) : (digits n).length=(n+1).log2 := by
  have h := Sentinel.linear (digits n)
  rw [recover] at h
  omega
theorem writePrim : Primrec digits :=
  (LinearBridge.readPrim.comp (Primrec.nat_add.comp .id (.const 1))).of_eq slow
theorem readPrim : Primrec value :=
  Primrec.nat_sub.comp LinearBridge.codePrim (.const 1)

theorem run (c : Code) (n : ℕ) :
    Description.run (adapt c) (digits n)=(Code.eval c n).map digits := by
  rw [Description.run,recover,adapted,Part.map_map]
  exact congrArg (fun f => (Code.eval c n).map f) (funext slow)

#print axioms Relay.Typed.syntactic
#print axioms Relay.Typed.predecessor
#print axioms Relay.Typed.adapted
#print axioms Relay.Typed.left
#print axioms Relay.Typed.right
#print axioms Relay.Typed.width
#print axioms Relay.Typed.writePrim
#print axioms Relay.Typed.readPrim
#print axioms Relay.Typed.run
end Relay.Typed
