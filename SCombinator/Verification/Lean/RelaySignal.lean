import RelayObserve

/- Primitive-recursive access to the physical reader. Work here concerns
   computability, independently of memory and time bounds for an interpreter. -/
namespace Relay.Signal
open Bare Bare.Tree
open Syntax (Bits code)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev Word := List Nat
abbrev State := Nat × Word

theorem powers : Primrec (fun n : Nat => (2:Nat)^n) := by
  let f := fun (_ : Nat) (x : Nat) => x*2
  have p : Primrec₂ f := Primrec.nat_mul.comp Primrec.snd (.const 2)
  apply (Primrec.nat_rec₁ 1 p).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    exact congrArg (fun z => z*2) ih

theorem cell (tab : Nat) : Primrec₂ (Product.unit tab) := by
  have bit : Primrec (fun b : Bool => if b then (1:Nat) else 0) := by
    exact (Primrec.cond Primrec.id (.const 1) (.const 0)).of_eq (by intro b; cases b <;> rfl)
  have field : Primrec₂ Product.atBit :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .fst) (bit.comp .snd)
  have j := powers.comp (Primrec.nat_mul.comp (.const 9) field)
  exact (Primrec.nat_mod.comp (Primrec.nat_div.comp (.const tab) j) (.const 512)).to₂.of_eq
    (by intro q b; simp [Product.unit,Nat.shiftRight_eq_div_pow])

def push (tab : Nat) (s : State) (b : Bool) :=
  let d := Product.unit tab s.1 b
  (d/4,s.2 ++ [d%4])
theorem pushPrim (tab : Nat) : Primrec₂ (push tab) := by
  have d : Primrec (fun p : State × Bool => Product.unit tab p.1.1 p.2) :=
    (cell tab).comp (Primrec.fst.comp .fst) .snd
  exact (Primrec.nat_div.comp d (.const 4)).pair
    (Primrec.list_concat.comp (Primrec.snd.comp .fst) (Primrec.nat_mod.comp d (.const 4)))

theorem scan (tab q : Nat) (l : Bits) (w : Word) :
    (l.foldl (push tab) (q,w)).2 = w ++ Product.read tab q l := by
  induction l generalizing q w with
  | nil => simp [Product.read]
  | cons b l ih =>
    rw [List.foldl_cons,push]
    simp only [ih,Product.read,List.append_assoc,List.cons_append,List.nil_append]

theorem mealy (tab q : Nat) : Primrec (Product.read tab q) := by
  have g : Primrec (fun l : Bits => l.foldl (push tab) (q,[])) :=
    Primrec.list_foldl (h:=fun (_ : Bits) (p : State × Bool) => push tab p.1 p.2)
      Primrec.id (.const (q,[])) ((pushPrim tab).comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact (Primrec.snd.comp g).of_eq (fun l => scan tab q l [])

theorem payPrim : Primrec Pace.pay := by
  let add := fun (b : Nat) (w : Word) => if b=0 then w else b::w
  have h : Primrec₂ add :=
    Primrec.ite (Primrec.eq.comp .fst (.const 0)) .snd (Primrec.list_cons.comp .fst .snd)
  have g : Primrec (fun w : Word => w.foldr add []) :=
    Primrec.list_foldr (h:=fun (_ : Word) (p : Nat × Word) => add p.1 p.2)
      Primrec.id (.const []) (h.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  apply g.of_eq
  intro w
  unfold Pace.pay
  induction w with
  | nil => rfl
  | cons b w ih => by_cases e : b=0 <;> simp [add,ih,e]

def phase (q : Nat) := if q ≤ 37 then q+1 else 26
theorem phasePrim : Primrec phase :=
  Primrec.ite (Primrec.nat_le.comp .id (.const 37))
    (Primrec.nat_add.comp .id (.const 1)) (.const 26)
theorem phaseEq (q : Fin 39) : phase q.val = (Stream.advance q).val := by
  unfold phase Stream.advance
  split <;> split <;> first | rfl | omega

def keep (s : State) (b : Nat) : State :=
  if b=3 then (s.1,s.2++[b])
  else (phase s.1,if s.1=29 then s.2++[b] else s.2)
theorem keepPrim : Primrec₂ keep := by
  have a : Primrec (fun p : State × Nat => p.1.1) := Primrec.fst.comp .fst
  have b : Primrec (fun p : State × Nat => p.1.2) := Primrec.snd.comp .fst
  have c := Primrec.list_concat.comp b (Primrec.snd (α:=State) (β:=Nat))
  exact Primrec.ite (Primrec.eq.comp .snd (.const 3)) (a.pair c)
    ((phasePrim.comp a).pair (Primrec.ite (Primrec.eq.comp a (.const 29)) c b))

theorem strip (q : Fin 39) (l w : Word) :
    (l.foldl keep (q.val,w)).2 = w ++ Stream.strip q l := by
  induction l generalizing q w with
  | nil => simp [Stream.strip]
  | cons b l ih =>
    by_cases h : b=3
    · simp [keep,h,Stream.strip,ih]
    · simp only [List.foldl_cons,keep,ite_eq_right h,phaseEq]
      by_cases k : q.val=29 <;> simp [h,k,Stream.strip,ih]

theorem stripPrim : Primrec (Stream.strip 0) := by
  have g : Primrec (fun l : Word => l.foldl keep (0,[])) :=
    Primrec.list_foldl (h:=fun (_ : Word) (p : State × Nat) => keep p.1 p.2)
      Primrec.id (.const (0,[])) (keepPrim.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact (Primrec.snd.comp g).of_eq (fun l => strip 0 l [])

def read (s : Bits) (n : Nat) :=
  Stream.strip 0 (Pace.pay (Product.read Product.small 1 (Observe.bits s n)))
theorem readPrim : Primrec₂ read :=
  stripPrim.comp (payPrim.comp ((mealy Product.small 1).comp Observe.bitsPrim))
theorem physical (t : Tree) (n : Nat) : read (code t) n = Stream.read t n := by
  rw [read,Observe.bitsCode,Stream.response]
  rfl

#print axioms Relay.Signal.cell
#print axioms Relay.Signal.mealy
#print axioms Relay.Signal.payPrim
#print axioms Relay.Signal.stripPrim
#print axioms Relay.Signal.readPrim
#print axioms Relay.Signal.physical
end Relay.Signal
