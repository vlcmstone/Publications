import F50Layers

/- A response records the Boolean exit only. We distinguish empty from a
   low leading bit by asking rank two *before* asking rank one. Reading the
   next digit extends the question, without modifying the original list. -/
namespace Fixed50.Responses
open Bare Bare.Tree Relay
open Input (A B G)
open Machine (Eval)
open Access (Port)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {k : Tree} {l r o u x y a : List Tree} {b c : Bool} {j : Nat} {w v : Word}

/-- A necessary inversion on derivations. The default does not assert that
    an arbitrary ill-formed instruction actually evaluates like A. -/
def Forced (k : Tree) (l r : List Tree) (b : Bool) (o : List Tree) : Prop :=
  match k with
  | app (app S (app S (app (app S (app S (app (app S (app S k)) (app S (app S (app S h)))))) (app S S)))) S =>
    Eval k (h::l) (h::r) b o
  | app _ (app S (app S (app S S))) =>
    match r with
    | [] => (b,o) = (true,[])
    | h::t => Eval h l t b o
  | app _ (app S (app (app S S) S)) =>
    match r with
    | [] => False
    | h::t => Eval h l (h::t) b o
  | _ =>
    match l with
    | [] => (b,o) = (false,r)
    | h::t => Eval h t r b o

theorem forced (g : Eval k l r b o) : Forced k l r b o := by
  cases g with
  | put _ _ h => exact h
  | left h => exact h
  | right h => exact h
  | peek h => exact h
  | miss => rfl
  | hit => rfl

theorem unique (g : Eval k l r b o) (e : Eval k l r c u) : (b,o) = (c,u) := by
  induction g generalizing c u with
  | put _ _ _ ih => exact ih (forced e)
  | left _ ih => exact ih (forced e)
  | right _ ih => exact ih (forced e)
  | peek _ ih => exact ih (forced e)
  | miss t => exact (show (c,u) = (false,t) from forced e).symm
  | hit => exact (show (c,u) = (true,[]) from forced e).symm

def Reply (x : List Tree) (k : Tree) (l : List Tree) (b : Bool) :=
  ∃ o, Eval k l x b o
def Refines (x y : List Tree) : Prop :=
  ∀ {k l b}, Reply x k l b → Reply y k l b

theorem agree (g : Reply x k l b) (h : Reply x k l c) : b = c := by
  obtain ⟨_,f⟩ := g
  obtain ⟨_,e⟩ := h
  exact congrArg Prod.fst (unique f e)

def probe (n : Nat) : List Tree := Access.testAt ⟨0,.probe,0,[],n,none,0⟩
def tailAt (a : List Tree) := a ++ Access.changes .balanced .pop
def Reports (x : List Tree) : List Tree → Word → Prop
  | a, [] => Reply x A (a ++ probe 2) false
  | a, b::w => Reply x A (a ++ probe 2) true ∧
      Reply x A (a ++ probe 1) (!b) ∧ Reports x (tailAt a) w

theorem read (p : Port .balanced x a j w) : Reports x a w := by
  induction w generalizing a with
  | nil => exact ⟨[],Access.check (i:=⟨0,.probe,j,[],2,none,0⟩) p⟩
  | cons b w ih =>
    exact ⟨⟨[],Access.check (i:=⟨0,.probe,j,[],2,none,0⟩) p⟩,
      ⟨[],Access.check (i:=⟨0,.probe,j,[],1,none,0⟩) p⟩,
      ih (Access.port p .pop rfl)⟩

theorem transfer (h : Refines x y) (p : Reports x a w) : Reports y a w := by
  induction w generalizing a with
  | nil => exact h p
  | cons b w ih =>
    rw [Reports] at p ⊢
    exact ⟨h p.1,h p.2.1,ih p.2.2⟩

/-- It suffices to compare Boolean replies at the admissible addresses,
    provided the admissible family is closed under one more pop. -/
theorem compareWords {D : List Tree → Prop}
    (ext : ∀ {l}, D l → D (tailAt l))
    (eq : ∀ {l} (n : Nat) {b c}, D l →
      Reply x A (l ++ probe n) b → Reply y A (l ++ probe n) c → b = c)
    (u : D a) (p : Reports x a w) (q : Reports y a v) : w = v := by
  induction w generalizing a v with
  | nil =>
    cases v with
    | nil => rfl
    | cons c v =>
      change Reply x A (a ++ probe 2) false at p
      rw [Reports] at q
      cases eq 2 u p q.1
  | cons b w ih =>
    rw [Reports] at p
    cases v with
    | nil =>
      change Reply y A (a ++ probe 2) false at q
      cases eq 2 u p.1 q
    | cons c v =>
      rw [Reports] at q
      have e : (!b) = (!c) := eq 1 u p.2.1 q.2.1
      have f : b = c := by simpa using congrArg Bool.not e
      exact congrArg₂ List.cons f (ih (ext u) p.2.2 q.2.2)

theorem single (p : Reports x a w) (q : Reports x a v) : w = v :=
  compareWords (D:=fun _ => True) (fun _ => True.intro)
    (by intro l n b c d h g; exact agree h g) True.intro p q

theorem exactPort (p : Port .balanced x a j w) : Reports x a v ↔ w = v := by
  exact ⟨fun h => single (read p) h, fun h => h ▸ read p⟩

#print axioms Fixed50.Responses.forced
#print axioms Fixed50.Responses.unique
#print axioms Fixed50.Responses.agree
#print axioms Fixed50.Responses.read
#print axioms Fixed50.Responses.transfer
#print axioms Fixed50.Responses.compareWords
#print axioms Fixed50.Responses.single
#print axioms Fixed50.Responses.exactPort
end Fixed50.Responses
