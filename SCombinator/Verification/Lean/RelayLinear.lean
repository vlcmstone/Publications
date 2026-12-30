import PartrecTape
import Sentinel
import Mathlib.Computability.Primrec.List

namespace LinearBridge
open Sentinel (Bits State)
open StandardBridge
noncomputable section

theorem codePrim : Primrec Sentinel.encode := by
  have step : Primrec (fun p : Bool × ℕ => Sentinel.push p.1 p.2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .snd)
      (Primrec.cond .fst (.const 1) (.const 0))
  exact Primrec.list_foldr (h:=fun (_ : Bits) (p : Bool × ℕ) => Sentinel.push p.1 p.2)
    Primrec.list_reverse (.const 1) (step.comp Primrec.snd).to₂

theorem peelPrim : Primrec Sentinel.peel := by
  have odd : Primrec (fun s : State => s.1%2 == 1) :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (.const 2))
      (Primrec.const 1)).decide).of_eq (fun s => by simp only [Bool.beq_eq_decide_eq])
  exact Primrec.ite (Primrec.nat_le.comp Primrec.fst (.const 1)) Primrec.id
    ((Primrec.nat_div.comp Primrec.fst (.const 2)).pair (Primrec.list_cons.comp odd .snd))

theorem iterEq (s : State) (n : ℕ) :
   Nat.rec (motive:=fun _ => State) s (fun _ q => Sentinel.peel q) n =
     Sentinel.repeatStep n s := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Sentinel.peel ih

theorem readPrim : Primrec Sentinel.slow := by
  have h : Primrec₂ (fun (_ : ℕ) (s : ℕ × State) => Sentinel.peel s.2) :=
    (peelPrim.comp (Primrec.snd.comp Primrec.snd)).to₂
  have g : Primrec (fun n : ℕ => Sentinel.repeatStep n (n,[])) :=
    (Primrec.nat_rec' Primrec.id (Primrec.id.pair (.const ([] : Bits))) h).of_eq
      (fun n => iterEq (n,[]) n)
  exact Primrec.snd.comp g

variable {F : Bits →. Bits}
def lifted (F : Bits →. Bits) (n : ℕ) := (F (Sentinel.slow n)).map Sentinel.encode

theorem liftPartrec (h : Partrec F) : Partrec (lifted F) :=
  (h.comp readPrim.to_comp).map (g:=fun (_ : ℕ) (w : Bits) => Sentinel.encode w)
    (codePrim.to_comp.comp Computable.snd).to₂

theorem membership (n j : ℕ) :
    j ∈ lifted F n ↔ Sentinel.lifted (fun x y => y ∈ F x) n j := by
  rw [lifted,Part.mem_map_iff]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨y,h,rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨y,h,rfl⟩

theorem exactPairs (h : Partrec F) :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ x y, y ∈ F x ↔
      Beacon.Answer Bare.orbit (seed T p (Sentinel.encode x)) (io (Sentinel.encode y)) := by
  obtain ⟨n,p,T,g⟩ := StandardBridge.naturals (liftPartrec h)
  refine ⟨n,p,T,fun x y => ?_⟩
  rw [← g]
  exact (Sentinel.naturals (F:=fun a b => b ∈ F a) (A:=fun a b => b ∈ lifted F a)
    (fun a b => membership a b) x y).symm

theorem allWords (h : Partrec F) :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ x out,
    Beacon.Answer Bare.orbit (seed T p (Sentinel.encode x)) out ↔
      ∃ y, y ∈ F x ∧ out=Sentinel.words io y := by
  obtain ⟨n,p,T,g⟩ := StandardBridge.route (liftPartrec h)
  refine ⟨n,p,T,?_⟩
  apply Sentinel.transfer (F:=fun a b => b ∈ F a)
    (A:=fun a b => Beacon.Answer Bare.orbit (seed T p a) b)
  intro i out
  rw [g]
  simp only [membership]

open Turing Turing.PartrecToTM2 Turing.ToPartrec
def digits : Bits → PosNum
  | [] => .one
  | false::s => .bit0 (digits s)
  | true::s => .bit1 (digits s)

theorem val (s : Bits) : ((digits s : PosNum) : ℕ) = Sentinel.low s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change _ = Sentinel.push b (Sentinel.low s)
    cases b <;> simp only [digits,PosNum.cast_bit0,PosNum.cast_bit1,ih,Sentinel.push] <;> simp <;> omega

def letter (b : Bool) : Γ' := bif b then .bit1 else .bit0
theorem spells (s : Bits) : trPosNum (digits s) = s.map letter ++ [.bit1] := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b <;> simp [digits,trPosNum,letter,ih]

theorem symbols (s : Bits) :
    (numeral (Sentinel.encode s)).reverse = Γ'.cons :: .bit1 :: s.map letter := by
  change (trNum (Sentinel.low s.reverse : Num) ++ [Γ'.cons]).reverse = _
  rw [← val,PosNum.of_to_nat,trNum,spells]
  simp [List.map_reverse]

def track (a : Γ') : Cell :=
  (false,Function.update (fun _ => none) K'.main (some a))
def header : Cell := (true,(track .cons).2)
def block (b : Bool) := (word (track (letter b))).toList
def introBits := (word header).toList ++ block true
def literal (s : Bits) := introBits ++ s.flatMap block

theorem cells (s : Bits) :
    initial (Sentinel.encode s) = header :: track .bit1 :: s.map (fun b => track (letter b)) := by
  unfold initial TM2to1.trInit
  rw [symbols]
  change header :: track .bit1 :: (s.map letter).map track = _
  rw [List.map_map]
  rfl

theorem substitution (s : Bits) : Sentinel.words io s = literal s := by
  unfold Sentinel.words io
  rw [cells]
  simp only [binary,List.flatMap_cons,List.flatMap_map,literal,introBits,List.append_assoc]
  rfl

theorem blockLength (s : Bits) : (s.flatMap block).length = 13*s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,show (block b).length=13 from rfl]
    omega

theorem linear (s : Bits) : (Sentinel.words io s).length = 13*(s.length+2) := by
  rw [substitution,literal,List.length_append,blockLength,show introBits.length=26 from rfl]
  omega

theorem primLiteral : Primrec literal := by
  have b : Primrec block := (Primrec.cond Primrec.id (.const (block true)) (.const (block false))).of_eq
    (by intro i; cases i <;> rfl)
  exact Primrec.list_append.comp (.const introBits)
    (Primrec.list_flatMap (g:=fun (_ : Bits) x => block x) Primrec.id (b.comp Primrec.snd).to₂)

theorem linearPost (h : Partrec F) :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ s out,
    PostBridge.Graph T p (literal s) out ↔ ∃ z, z ∈ F s ∧ out=literal z := by
  obtain ⟨n,p,T,r⟩ := StandardBridge.post (liftPartrec h)
  refine ⟨n,p,T,fun s out => ?_⟩
  have i : ∀ a b, PostBridge.Graph T p (io a) b ↔
      ∃ j, Sentinel.lifted (fun x y => y ∈ F x) a j ∧ b=io j := by
    intro a b
    rw [r]
    simp only [membership]
  have e := Sentinel.transfer (F:=fun a b => b ∈ F a) (io:=io)
    (A:=fun a b => PostBridge.Graph T p (io a) b) i s out
  rw [← substitution]
  simp only [← substitution]
  exact e

end
end LinearBridge
#print axioms LinearBridge.codePrim
#print axioms LinearBridge.readPrim
#print axioms LinearBridge.liftPartrec
#print axioms LinearBridge.exactPairs
#print axioms LinearBridge.allWords
#print axioms LinearBridge.symbols
#print axioms LinearBridge.cells
#print axioms LinearBridge.substitution
#print axioms LinearBridge.linear
#print axioms LinearBridge.primLiteral
#print axioms LinearBridge.linearPost
