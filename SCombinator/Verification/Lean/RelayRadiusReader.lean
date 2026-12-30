import RelayRadiusIterate

/- Total local evaluator. The bound is reset on the actual input
   of each side. A failed trial always keeps the unmodified operand. -/
namespace Relay.Radius
open Bare Bare.Tree Free Contract
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms)
open Fresh (Level atLevel Develop Rim Cut)
open Early (Clear Opened Mount Seek Good)
open Intact (Reset)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids js : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r s : List Tree} {P : Tree → Prop}

open Early (Patch search searchOK)
open Look (Label spot walk terminal)


def inspect (x : Tree) : Tree :=
  match search (19 * height x) x with
  | none => x
  | some y => if (arms (scan y).2).isSome then y else x

def reader (p : Fin n) : Bits → Tape.Cfg n → Tree → Option (Label n)
  | [],c,_ => some (c,none)
  | i::s,c,x =>
    match arms (scan x).2 with
    | none => none
    | some (a,b) =>
      let y := inspect (bif i then b else a)
      match spot p c y with
      | none => none
      | some (.inl w) => terminal c w s
      | some (.inr d) => reader p s d y

theorem stay (h : Seek x y) (e : arms (scan y).2=none) : inspect x=x := by
  unfold inspect
  cases t : search (19 * height x) x with
  | none => rfl
  | some z =>
    have d := (searchOK t).unique h
    subst z
    simp [e]

theorem reveal (h : Region P x) (g : Good x) (f : Seek x y) (m : Mount y a b r) :
    inspect x=y := by
  have e : search (19 * height x) x=some y := ((unfoldOpen h g m).mp f).fuel
  simp [inspect,e,m.read]

theorem sameView (law : Laws v) (q : Patch x y) (d : Region (Offspring v p M u) x) :
    (∀ c, spot p c (inspect x)=spot p c y) ∧
    ∀ c s, reader p s c (inspect x)=walk p s c y := by
  induction q with
  | still f e =>
    rw [stay f e]
    refine ⟨fun _ => rfl,?_⟩
    intro c word
    cases word with
    | nil => rfl
    | cons => rw [reader,walk,Early.idle f e]
  | @split x y a b d' t r g f m h k left right =>
    obtain ⟨i,j⟩ := d.branches _ f.path _ _ m.read
    obtain ⟨i₂,i₃⟩ := left (i.region law)
    obtain ⟨j₂,j₃⟩ := right (j.region law)
    rw [reveal d g f m]
    refine ⟨fun _ => m.spot _ _,?_⟩
    intro c word
    cases word with
    | nil => rfl
    | cons t' word =>
      rw [reader,walk,m.read,(m.change h.path k.path).1.read]
      cases t' with
      | false =>
        simp only [Bool.cond_false,i₂]
        cases spot p c d' with
        | none => rfl
        | some e => cases e with
          | inl => rfl
          | inr => exact i₃ _ _
      | true =>
        simp only [Bool.cond_true,j₂]
        cases spot p c t with
        | none => rfl
        | some e => cases e with
          | inl => rfl
          | inr => exact j₃ _ _

theorem localExact (law : Laws v) (h : Path (Compile.machine v (Cycle.image p M u) w) x)
    (q : Patch x y) (s : Bits) : reader p s c (inspect x)=walk p s c y :=
  (sameView law q ((root law p M u w).down h)).2 _ _

#print axioms Relay.Radius.stay
#print axioms Relay.Radius.reveal
#print axioms Relay.Radius.sameView
#print axioms Relay.Radius.localExact
end Relay.Radius
