import RelayTaggedTail

/- Refine the bottom side of a projection by its actual execution trace.
   A joint application is always fresh. Only an old node may pay alone. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term
open Intact (Proper)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Zone (r : Tree) : Tree → Term → Prop
 | copy {a b} : Proper r b → Path a b → Zone r a (old b)
 | joint {a b x y} : Zone r a b → Zone r x y → Zone r (app a x) (fresh b y)

inductive Fields (r : Tree) : List Tree → List Term → Prop
 | nil : Fields r [] []
 | cons {x y l m} : Zone r x y → Fields r l m → Fields r (x::l) (y::m)

variable {r a c x : Tree} {b y : Term} {l s : List Tree} {m : List Term}

theorem Zone.path (h : Zone r a b) : Path a (erase b) := by
  induction h with
  | copy _ p => exact p
  | joint _ _ i j => exact i.pair j

theorem Fields.lift (t : Fields r l m) (p : Zone r a b) :
    Zone r (chain a l) (push b m) := by
  induction t generalizing a b with
  | nil => exact p
  | cons f _ ih => exact ih (p.joint f)

theorem Fields.last (t : Fields r l m) (p : Zone r a b) :
    Fields r (l++[a]) (m++[b]) := by
  induction t with
  | nil => exact .cons p .nil
  | cons f _ ih => exact .cons f ih

theorem Fields.rel (h : Fields r l m) : Rel l (m.map erase) := by
  induction h with
  | nil => exact .nil
  | cons t _ ih => exact .cons t.path ih

theorem splitFields (k : Rel l s) (h : ∀ t ∈ s, Proper r t) : Fields r l (s.map old) := by
  induction k with
  | nil => exact .nil
  | cons f _ ih =>
    exact .cons (.copy (h _ (by simp)) f) (ih (fun t p => h t (List.mem_cons_of_mem _ p)))

def Column (r a : Tree) (b : Term) := Fields r (args a []) (stack b)

theorem initial {t : Tree} (k : Rel (args a []) (args t [])) : Column t a (old t) :=
  splitFields k (by
    cases t with
    | S => simp [args]
    | app f t =>
      exact Intact.below (b:=f) (m:=[t]) (.first rfl) (by
        intro u hu
        obtain rfl : u=t := List.mem_singleton.mp hu
        exact .second rfl))

theorem Column.extend (k : Column r a b) (p : Zone r x y) :
    Column r (app a x) (fresh b y) := by
  have e : args (app a x) []=args a []++[x] := BinaryShell.argCat a [] [x]
  unfold Column
  rw [e,stack]
  exact Fields.last k p

theorem expose (z : Zone r a b) :
    Column r a b ∨ ∃ u, H a=some u ∧ Zone r u b := by
  induction z with
  | copy h p =>
    rcases Cone.splitPath p with k|⟨u,e,g⟩
    · exact .inl (splitFields k (Intact.below h (by simp)))
    · exact .inr ⟨u,e,.copy h g⟩
  | @joint f g x y _ q ih _ =>
    rcases ih with k|⟨u,e,t⟩
    · exact .inl (k.extend q)
    · exact .inr ⟨app u x,(Growth.delta e [x]).1,t.joint q⟩

theorem exposed (k : Column r a b) (e : H a=some c) :
    ∃ d, step b=some d ∧ Zone r c d := by
  unfold Column at k
  unfold H at e
  unfold step
  generalize args a []=p at *
  generalize stack b=q at *
  cases k with
  | nil => contradiction
  | cons f k =>
    cases k with
    | nil => contradiction
    | cons g k =>
      cases k with
      | nil => contradiction
      | cons x q =>
        cases e
        exact ⟨_,rfl,q.lift ((f.joint x).joint (g.joint x))⟩

#print axioms Relay.Tagged.Zone.path
#print axioms Relay.Tagged.Fields.rel
#print axioms Relay.Tagged.initial
#print axioms Relay.Tagged.expose
#print axioms Relay.Tagged.exposed
end Relay.Tagged
