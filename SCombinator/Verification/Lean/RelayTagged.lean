import RelayLongCalls

/- An old subtree is atomic until its column is requested. Every application
   assembled by a head contraction has a separate constructor. Equality of
   shapes can never turn a new application back into an old one. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Term where
 | old (t : Tree)
 | fresh (a b : Term)

open Term
def erase : Term → Tree
 | old t => t
 | fresh a b => app (erase a) (erase b)

def anchor : Term → Tree
 | old t => t
 | fresh a _ => anchor a

def stack : Term → List Term
 | old t => (args t []).map old
 | fresh a b => stack a ++ [b]

def outside : Term → List Term
 | old _ => []
 | fresh a b => outside a ++ [b]

def push (t : Term) (s : List Term) := s.foldl fresh t

theorem append (t : Term) (s u : List Term) :
    push (push t s) u=push t (s++u) := by simp [push]

theorem keep (t : Term) (s : List Term) : anchor (push t s)=anchor t := by
  induction s generalizing t with
  | nil => rfl
  | cons a s ih => exact ih (fresh t a)

theorem display (t : Term) : push (old (anchor t)) (outside t)=t := by
  induction t with
  | old => rfl
  | fresh a b l _ =>
    rw [anchor,outside,← append,l]
    rfl

theorem fields (t : Term) (s : List Term) : stack (push t s)=stack t++s := by
  induction s generalizing t with
  | nil => exact (List.append_nil _).symm
  | cons a s ih =>
    change stack (push (fresh t a) s)=_
    rw [ih,stack,List.append_assoc];rfl

theorem value (t : Term) (s : List Term) :
    erase (push t s)=chain (erase t) (s.map erase) := by
  induction s generalizing t with
  | nil => rfl
  | cons a s ih => exact ih (fresh t a)

theorem boundary (t : Term) :
    erase t=chain (anchor t) ((outside t).map erase) := by
  have e := value (old (anchor t)) (outside t)
  rw [display] at e
  exact e

theorem columns (t : Term) : (stack t).map erase=args (erase t) [] := by
  induction t with
  | old a => simp [stack,List.map_map,Function.comp_def,erase]
  | fresh a b l _ =>
    rw [stack,List.map_append,l,List.map_singleton,erase]
    exact (BinaryShell.argCat (erase a) [] [erase b]).symm

def contract : List Term → Option Term
 | f::g::x::s => some (push (fresh (fresh f x) (fresh g x)) s)
 | _ => none
def step (t : Term) := contract (stack t)
def run (r : Tree) : Nat → Option Term
 | 0 => some (old r)
 | i+1 => (run r i).bind step

theorem stepOK (t : Term) : (step t).map erase=H (erase t) := by
  rw [step,H,← columns]
  generalize stack t=l
  cases l with
  | nil => rfl
  | cons f l =>
    cases l with
    | nil => rfl
    | cons g l =>
      cases l with
      | nil => rfl
      | cons x s => exact congrArg some (value (fresh (fresh f x) (fresh g x)) s)

theorem runOK {r : Tree} {i : Nat} {t : Term} (h : run r i=some t) :
    orbit r i=some (erase t) := by
  induction i generalizing t with
  | zero => cases h;rfl
  | succ i ih =>
    rw [run] at h
    cases e : run r i with
    | none => rw [e] at h;contradiction
    | some a =>
      rw [e,Option.bind_some] at h
      rw [orbit,ih e,Option.bind_some,← stepOK,h];rfl

#print axioms Relay.Tagged.keep
#print axioms Relay.Tagged.display
#print axioms Relay.Tagged.fields
#print axioms Relay.Tagged.boundary
#print axioms Relay.Tagged.columns
#print axioms Relay.Tagged.stepOK
#print axioms Relay.Tagged.runOK
end Relay.Tagged
