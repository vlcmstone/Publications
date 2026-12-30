import RelayColumnObserver

/- One inverse step of the H function on a regular observable.
   Keep the old value as well as a pending set of zero, one or two
   arguments, or the value of the reduct after the third argument. -/
namespace Relay.Inverse
open Bare Bare.Tree Contract
open Column (Observer fold product both)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α β γ : Type} {t : Tree}

inductive Phase (α : Type)
 | none
 | one (f : α)
 | two (f g : α)
 | done (a : α)

def put (d : Observer α) : Phase α → α → Phase α
 | .none,f => .one f
 | .one f,g => .two f g
 | .two f g,x => .done (d.pair (d.pair f x) (d.pair g x))
 | .done a,x => .done (d.pair a x)

def join (d : Observer α) (a b : α × Phase α) := (d.pair a.1 b.1,put d a.2 b.1)
def start (d : Observer α) := (d.start,Phase.none (α:=α))
def feed (d : Observer α) (s : Phase α) (l : List Tree) :=
  l.foldl (fun u x => put d u (d.run x)) s

theorem form (d : Observer α) (t : Tree) :
    fold (start d) (join d) t = (d.run t,feed d .none (args t [])) := by
  induction t with
  | S => rfl
  | app a b l r =>
    have e : args (app a b) []=args a []++[b] := BinaryShell.argCat a [] [b]
    rw [fold,l,r,e]
    unfold feed
    rw [List.foldl_append]
    rfl

theorem finish (d : Observer α) (t : Tree) (l : List Tree) :
    feed d (.done (d.run t)) l=.done (d.run (chain t l)) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => exact ih (app t a)

theorem third (d : Observer α) (f g x : Tree) (l : List Tree) :
    feed d .none (f::g::x::l) = .done (d.run (chain (app (app f x) (app g x)) l)) :=
  finish d (app (app f x) (app g x)) l

def out : Phase α → Option α
 | .done a => some a
 | _ => none

theorem step (d : Observer α) (t : Tree) :
    out (fold (start d) (join d) t).2=(H t).map d.run := by
  rw [form,H]
  generalize args t []=l
  cases l with
  | nil => rfl
  | cons f l =>
    cases l with
    | nil => rfl
    | cons g l =>
      cases l with
      | nil => rfl
      | cons x l =>
        change out (feed d .none (f::g::x::l))=_
        rw [third]
        rfl

def phases (l : List α) :=
  Phase.none::(l.map Phase.one ++ product Phase.two l l ++ l.map Phase.done)

theorem member (d : Observer α) (l : List Tree) : feed d .none l∈phases d.states := by
  have one (a : Tree) : Phase.one (d.run a) ∈ d.states.map Phase.one :=
    List.mem_map.mpr ⟨_,d.runOK a,rfl⟩
  have final (a : Tree) : Phase.done (d.run a) ∈ d.states.map Phase.done :=
    List.mem_map.mpr ⟨_,d.runOK a,rfl⟩
  cases l with
  | nil => exact List.Mem.head _
  | cons f l =>
    apply List.mem_cons_of_mem
    cases l with
    | nil => exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (one f))))
    | cons g l =>
      cases l with
      | nil =>
        exact List.mem_append.mpr (.inl (List.mem_append.mpr
          (.inr (both Phase.two (d.runOK f) (d.runOK g)))))
      | cons x l => rw [third];exact List.mem_append.mpr (.inr (final _))

def lift (d : Observer α) : Observer (α × Phase α) :=
  ⟨start d,join d,product Prod.mk d.states (phases d.states),by
    intro x
    rw [form]
    exact both Prod.mk (d.runOK x) (member d _)⟩

theorem lifted (d : Observer α) (x : Tree) :
    ((lift d).run x).1 = d.run x ∧ out ((lift d).run x).2=(H x).map d.run :=
  ⟨congrArg Prod.fst (form d x),step d x⟩

#print axioms Relay.Inverse.form
#print axioms Relay.Inverse.finish
#print axioms Relay.Inverse.third
#print axioms Relay.Inverse.step
#print axioms Relay.Inverse.member
#print axioms Relay.Inverse.lifted
end Relay.Inverse
