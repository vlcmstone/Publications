import RelaySyntax
/- Full domain of finite trees. No hypothesis about the source simulation. -/
namespace Relay.Syntax
open Bare Bare.Tree
set_option maxHeartbeats 960000

def bit (x : Bits) : Option Bool :=
  if x=code (Lock.tag false) then some false
  else if x=code (Lock.tag true) then some true else none
theorem bitPrim : Primrec bit :=
  Primrec.ite (Primrec.eq.comp .id (.const _)) (.const _)
    (Primrec.ite (Primrec.eq.comp .id (.const _)) (.const _) (.const _))
theorem bitCode (k : Tree) : bit (code k) =
    (if k=Lock.tag false then some false else if k=Lock.tag true then some true else none) := by
  simp only [bit,injective.eq_iff]

abbrev Record := Bits × Bool × Bool × Bool × Option Bool
def blank : Record := ([false],false,false,false,none)
def combine (x y : Record) : Record :=
  (pair x.1 y.1, decide (x.1 = [false]) && !decide (y.1 = [false]), x.2.1, y.2.2.1,
     bif y.2.2.2.1 then bit x.1 else none)
def check (x : Bits) := (parse blank combine x).2.2.2.2
theorem combinePrim : Primrec₂ combine := by
  have v : Primrec (fun u : Record => decide (u.1=[false])) :=
    (Primrec.eq.comp Primrec.fst (.const [false])).decide
  have a : Primrec (fun u : Record => u.2.1) := Primrec.fst.comp .snd
  have b : Primrec (fun u : Record => u.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have c : Primrec (fun u : Record => u.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  exact (pairPrim.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    ((Primrec.and.comp (v.comp .fst) (Primrec.not.comp (v.comp .snd))).pair
      ((a.comp .fst).pair ((b.comp .snd).pair (Primrec.cond (c.comp .snd)
        (bitPrim.comp (Primrec.fst.comp .fst)) (.const none)))))
theorem checkPrim : Primrec check := by
  have h := parsePrim blank combine combinePrim
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h)))

def shape₁ : Tree → Bool
  | app S (app _ _) => true
  | _ => false
def shape₂ : Tree → Bool
  | app x _ => shape₁ x
  | _ => false
def shape₃ : Tree → Bool
  | app _ x => shape₂ x
  | _ => false
theorem localShape (k x : Tree) :
    (bif shape₃ x then bit (code k) else none) = Lock.check (app k x) := by
  rw [bitCode]
  match x with
  | S | app _ S | app _ (app S _) | app _ (app (app S S) _)
  | app _ (app (app S (app _ _)) _) | app _ (app (app (app _ _) _) _) => rfl

theorem summaryCode (t : Tree) : fold blank combine t =
    (code t,shape₁ t,shape₂ t,shape₃ t,Lock.check t) := by
  induction t with
  | S => rfl
  | app k x a b =>
    rw [fold,a,b,← localShape]
    cases k <;> cases x <;> rfl
theorem checkCode (t : Tree) : check (code t) = Lock.check t := by
  rw [check,parseCode,summaryCode]

def word (l : List Bits) := (l.flatMap (fun x => (check x).toList)).reverse
def mark (l : List Bits) := (l.drop 2).any (fun x => decide (x=code Beacon.flag))
def read (s : Bits) : Option Bits := bif mark (column s) then some (word (column s)) else none
theorem wordPrim : Primrec word :=
  Primrec.list_reverse.comp (Primrec.list_flatMap
    (g:=fun (_ : List Bits) x => (check x).toList) Primrec.id
    ((Primrec.optionToList.comp checkPrim).comp Primrec.snd).to₂)
theorem markPrim : Primrec mark :=
  Primrec.list_any (p:=fun (_ : List Bits) x => decide (x=code Beacon.flag))
    (Primrec.list_drop.comp (.const 2) .id)
    ((Primrec.eq.comp Primrec.snd (.const (code Beacon.flag))).decide).to₂
theorem readPrim : Primrec read :=
  Primrec.cond (markPrim.comp columnPrim)
    (Primrec.option_some.comp (wordPrim.comp columnPrim)) (.const none)
theorem wordCode (l : List Tree) : word (l.map code) = Lock.read l := by
  have k : (l.map code).flatMap (fun x => (check x).toList) =
      l.flatMap (fun x => (Lock.check x).toList) := by
    induction l <;> simp [checkCode, *]
  exact congrArg List.reverse k
theorem markCode (t : Tree) : mark (column (code t)) = true ↔ Beacon.On t := by
  rw [mark,columnCode,← List.map_drop]
  simp [List.any_eq_true,injective.eq_iff,Beacon.On,-List.map_drop]
theorem readCode (t : Tree) (w : Bits) :
    read (code t) = some w ↔ Beacon.On t ∧ Durable.read t = w := by
  rw [read,← markCode]
  cases e : mark (column (code t)) <;> simp [columnCode,wordCode,Durable.read]

#print axioms Relay.Syntax.bitCode
#print axioms Relay.Syntax.combinePrim
#print axioms Relay.Syntax.checkCode
#print axioms Relay.Syntax.readPrim
#print axioms Relay.Syntax.wordCode
#print axioms Relay.Syntax.markCode
#print axioms Relay.Syntax.readCode
end Relay.Syntax
