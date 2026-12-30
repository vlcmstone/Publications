import F50Sites
import F50Budget

/- Simultaneous induction for the bounded local reader and the finite
   address machine. No decoder for a legacy trailer is involved. -/
namespace Fixed50.Queries
open Bare Bare.Tree Relay Physical Free
open Sites (At)
open Relay.Early (Seek Patch)
open Relay.Look (arms scan walk spot)
open Relay.Question (DFA found root)
open Relay.Cache (supply result)
open Relay.Radius (reader inspect)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n m : Nat} {B x y : Tree} {p q : Fin n} {M : ROM.Machine n} {z : Word}

def Locations (B : Tree) :=
  ∀ {x y a b}, At B x → Seek x y → arms (Relay.Look.scan y).2=some (a,b) → Tagged.Find x y

theorem both (p : Fin n) (Q : DFA n m) (d : Locations B)
    (h : Patch x y) (a : At B x) :
    (Question.kids Q (inspect x) (result Q x) ∧ Question.answers Q x (supply Q 19 x)) ∧
    (∀ c, spot p c (inspect x)=spot p c y) ∧
    ∀ c s, reader p s c (inspect x)=walk p s c y := by
  induction h with
  | @still x y s e =>
    obtain ⟨r,h⟩ := Cache.no Q s e
    have j : Question.kids Q (inspect x) (result Q x) := by
      rw [Radius.stay s e,r]
      exact Question.blank (Early.idle s e)
    have o := Question.combine j
    rw [Radius.stay s e] at o
    refine ⟨⟨j,by rw [h];exact o⟩,?_⟩
    rw [Radius.stay s e]
    refine ⟨fun _ => rfl,?_⟩
    intro c word
    cases word with
    | nil => rfl
    | cons => rw [reader,walk,Early.idle s e]
  | @split x y l r u v t g s mount hl hr left right =>
    have j := d a s mount.read
    have i := Budget.reveal j
    obtain ⟨o,w⟩ := Cache.yes Q j mount.read
    obtain ⟨ll,ls,lw⟩ := left (.arm a s mount.read false)
    obtain ⟨rr,rs,rw'⟩ := right (.arm a s mount.read true)
    have ix : Question.kids Q (inspect x) (result Q x) := by
      rw [i,o]
      exact Question.join mount.read ll.2 rr.2
    refine ⟨⟨ix,by rw [w,← i]; exact Question.combine ix⟩,?_⟩
    rw [i]
    refine ⟨fun _ => mount.spot _ _,?_⟩
    intro c word
    cases word with
    | nil => rfl
    | cons bit word =>
      rw [reader,walk,mount.read,(mount.change hl.path hr.path).1.read]
      cases bit with
      | false =>
        simp only [Bool.cond_false,ls]
        cases spot p c u with
        | none => rfl
        | some e => cases e with
          | inl => rfl
          | inr => exact lw _ _
      | true =>
        simp only [Bool.cond_true,rs]
        cases spot p c v with
        | none => rfl
        | some e => cases e with
          | inl => rfl
          | inr => exact rw' _ _

def accepts (Q : DFA n m) (g : 0<n) (x : Tree) :=
  root Q ⟨0,g⟩ (result Q x)

theorem recognized (Q : DFA n m) (g : 0<n) :
    Column.Recognized (accepts Q g) :=
  (Cache.regular Q).map (fun h => root Q ⟨0,g⟩ (Cache.kids h))

theorem exactW (Q : DFA n m) (g : 0<n)
    (law : Sites.Local (atInput q M z)) (d : Locations (atInput q M z))
    (h : Path (atInput q M z) x) :
    (accepts Q g x=true ↔ found Q Q.start (View.W n x)) ∧
    (∀ s, View.W n x s=reader (ROM.zero q) s (Contract.input (ROM.zero q) z) (inspect x)) := by
  obtain ⟨y,f,_,eq,_⟩ := Sites.canonical law h
  obtain ⟨j,_,r⟩ := both (ROM.zero q) Q d f (.start h)
  have e : View.W n x = fun s => reader (ROM.zero q) s (Contract.input (ROM.zero q) z) (inspect x) := by
    funext s
    rw [eq,View.knows (h.trans f.path)]
    exact (r _ _).symm
  rw [e]
  exact ⟨Question.rootRead j.1 rfl,fun _ => rfl⟩

#print axioms Fixed50.Queries.both
#print axioms Fixed50.Queries.recognized
#print axioms Fixed50.Queries.exactW
end Fixed50.Queries
