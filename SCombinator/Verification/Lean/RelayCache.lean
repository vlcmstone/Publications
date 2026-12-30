import RelayHorizonPick
import RelayInverseGate
import RelayDirectBase

/- A marked term stores a proposal from its leftmost old occurrence.
   Extending it adds one letter at the front. An 8 always blocks this
   extension. A flag is permitted only with an immediate open pair. -/
namespace Relay.Cache
open Bare Bare.Tree
open Question (DFA Cube)
open Tagged (Term Allowed Silent anchor tail)
open Tagged.Term
open Early (Opened Clear)
open Markers (note)
open Inverse (Gate gate)
open Look (scan arms)
open Horizon (eval)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat} {x y : Tree} {d : Term} {l : List Tree}

abbrev Message (n m : Nat) := List Nat × Cube n m

structure Entry (n m : Nat) where
  gate : Gate
  instant : Bool
  offer : Option (Message n m)

def go (u : Entry n m) := !u.gate.cut && !u.gate.on

theorem clearGate (x : Tree) :
    (!(gate x).cut && !(gate x).on)=true ↔ Clear x := by
  cases e : (scan x).2 <;> simp [gate,Clear,e,Question.signal,Beacon.On]

theorem instantGate (x : Tree) : (gate x).opened=true ↔ Opened x := by
  simp only [gate,Opened,Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨a,b⟩,h⟩ => ⟨a,b,h⟩,fun ⟨a,b,h⟩ => ⟨_,h⟩⟩

def add (s : List Nat) (v : Message n m) : Message n m :=
  ((s++v.1).take (Trailer.width n+3),v.2)

def allow (i : Bool) (x : Tree) := decide (note x≠some 8 ∧ (i=true ∨ x≠Beacon.flag))

def extend (a b : Entry n m) : Entry n m :=
  ⟨Inverse.combine a.gate b.gate,a.instant,
    if allow a.instant b.gate.tag then a.offer.map (add (note b.gate.tag).toList) else none⟩

theorem permits (x y : Tree) (l : List Tree) :
    Allowed x (l++[y]) ↔ Allowed x l ∧ allow (gate x).opened (gate y).tag=true := by
  have e : (gate y).tag=Beacon.flag ↔ y=Beacon.flag := ShapeCode.sameFlag y
  have f : note (gate y).tag=note y := ShapeCode.sameLetter y
  simp only [Allowed,Silent,allow,decide_eq_true_eq,e,f,instantGate,List.mem_append,
    List.mem_singleton,ne_eq]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨⟨fun z k => a _ (.inl k),?_⟩,a _ (.inr rfl),?_⟩
    · exact h.imp_right (fun k j => k (.inl j))
    · exact h.imp_right (fun k j => k (.inr j.symm))
  · rintro ⟨⟨a,h⟩,b,g⟩
    refine ⟨?_,?_⟩
    · rintro z (k|rfl)
      · exact a z k
      · exact b
    · rcases h with p|p
      · exact .inl p
      · rcases g with q|q
        · exact .inl q
        · exact .inr (fun r => r.elim p (fun u => q u.symm))

theorem sum (s u : List Nat) (v : Message n m) :
    add s (add u v)=add (s++u) v := by
  unfold add
  simp only [List.append_assoc]
  have h (B : Nat) (a b : List Nat) :
      (a++b.take B).take B=(a++b).take B := by
    rw [List.take_append,List.take_append,List.take_take,Nat.min_eq_left (Nat.sub_le B a.length)]
  rw [h]

theorem extraWord (l : List Tree) (y : Tree) :
    Markers.read (l++[y])=(note y).toList++Markers.read l := by
  simp [Markers.read]
  cases note y <;> rfl

#print axioms Relay.Cache.clearGate
#print axioms Relay.Cache.instantGate
#print axioms Relay.Cache.permits
#print axioms Relay.Cache.sum
#print axioms Relay.Cache.extraWord
end Relay.Cache
