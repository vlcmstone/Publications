import RelayDomain

/- Factor an arbitrary inclusion into single additions. A request
   can extend below an absent transition without producing an answer. -/
namespace Relay.Ladder
open Canopy (Shape Extends)
open Forest (has)
open Search (Bits)
variable {l r a b c : Shape} {s : Bits}
inductive Add : Bits → Shape → Shape → Prop where
 | root : Add [] .leaf (.fork .leaf .leaf)
 | left {s : Bits} {a b : Shape} (r : Shape) : Add s a b → Add (false::s) (.fork a r) (.fork b r)
 | right {s : Bits} {a b : Shape} (l : Shape) : Add s a b → Add (true::s) (.fork l a) (.fork l b)

theorem identity (a : Shape) : Extends a a := by
  induction a with
  | leaf => exact .leaf _
  | fork _ _ u v => exact .fork u v

theorem Add.grow (g : Add s a b) : Extends a b := by
  induction g with
  | root => exact .leaf _
  | left _ _ h => exact .fork h (identity _)
  | right _ _ h => exact .fork (identity _) h

theorem Add.only (g : Add s a b) : ∀ t, t≠s → has b t=has a t := by
  induction g with
  | root =>
    intro t h
    cases t with
    | nil => contradiction
    | cons i t => cases i <;> rfl
  | left r _ ih =>
    intro t h
    cases t with
    | nil => rfl
    | cons i t =>
      cases i
      · exact ih _ (fun e => h (congrArg (List.cons false) e))
      · rfl
  | right l _ ih =>
    intro t h
    cases t with
    | nil => rfl
    | cons i t =>
      cases i
      · rfl
      · exact ih _ (fun e => h (congrArg (List.cons true) e))

theorem Add.new (g : Add s a b) : has a s=false ∧ has b s=true := by
  induction g with
  | root => exact ⟨rfl,rfl⟩
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

inductive Series : Shape → Shape → Prop where
 | stay (q : Shape) : Series q q
 | step {a b : Shape} {s : Bits} : Add s a b → Series a b
 | join {a b c : Shape} : Series a b → Series b c → Series a c

theorem Series.left (h : Series a b) (r : Shape) : Series (.fork a r) (.fork b r) := by
  induction h with
  | stay => exact .stay _
  | step g => exact .step (.left r g)
  | join _ _ i j => exact .join i j

theorem Series.right (h : Series a b) (l : Shape) : Series (.fork l a) (.fork l b) := by
  induction h with
  | stay => exact .stay _
  | step g => exact .step (.right l g)
  | join _ _ i j => exact .join i j

theorem empty (b : Shape) : Series .leaf b := by
  induction b with
  | leaf => exact .stay _
  | fork l r i j => exact .join (.step .root) (.join (i.left _) (j.right _))

theorem interpolate (h : Extends a b) : Series a b := by
  induction h with
  | leaf t => exact empty t
  | fork _ _ i j => exact .join (i.left _) (j.right _)

#print axioms Relay.Ladder.Add.grow
#print axioms Relay.Ladder.Add.only
#print axioms Relay.Ladder.Add.new
#print axioms Relay.Ladder.interpolate
end Relay.Ladder
