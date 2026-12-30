import F50Cube
import RelayAcross
import RelayClarity

/- A persistent physical position, with false=left and true=right.
   The outermost test is syntactic. Eligibility of a scheduled local
   head needs stronger protection, only along its own context. -/
namespace Fixed50.Deadline
open Bare Bare.Tree Relay Free
open LeftmostH (ar root Step)
open Contract (chain)
open Relay.Fibre (Live)
open Relay.Interleaved (Across)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
abbrev Address := List Bool
variable {x y z a b t : Tree} {p : Address} {i j : Nat}

inductive Outer : Address → Tree → Tree → Prop where
  | here (f g x : Tree) : Outer [] (app (app (app S f) g) x) (app (app f x) (app g x))
  | left {p : Address} {x y a : Tree} : root (app x a)=none → Outer p x y →
      Outer (false::p) (app x a) (app y a)
  | right {p : Address} {x y a : Tree} : root (app a x)=none → Outer p x y →
      Outer (true::p) (app a x) (app a y)

theorem Outer.unique (e : Outer p x y) (d : Outer p x z) : y=z := by
  induction e generalizing z with
  | here => cases d; rfl
  | left _ _ ih => cases d with | left _ g => rw [ih g]
  | right _ _ ih => cases d with | right _ g => rw [ih g]

theorem Outer.step (e : Outer p x y) : Step x y := by
  induction e with
  | here => exact .here _ _ _
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem extended (d : Outer p x y) (h : 3≤ar x) (r : List Tree) :
    Outer (List.replicate r.length false ++ p) (chain x r) (chain y r) := by
  induction r generalizing x y p with
  | nil => exact d
  | cons a r ih =>
    have u : 3 < ar (app x a) := by rw [ar];omega
    have e := ih (Outer.left (LeftmostH.noRoot _ u) d) (Nat.le_of_lt u)
    rw [List.length_cons,← List.replicate_append_replicate,List.append_assoc]
    exact e

def index (x : Tree) := List.replicate ((args x []).length-3) false

theorem atHead (h : H x=some y) : Outer (index x) x y := by
  have b : chain S (args x [])=x := Contract.build x []
  unfold H at h
  unfold index
  generalize args x []=r at h b ⊢
  cases r with
  | nil => contradiction
  | cons f r =>
    cases r with
    | nil => contradiction
    | cons g r =>
      cases r with
      | nil => contradiction
      | cons a r =>
        cases h
        rw [← b]
        have e := extended (.here f g a) (by simp [ar]) r
        rw [List.append_nil] at e
        exact e

inductive Due : Address → Tree → Tree → Prop where
  | head {x y : Tree} : H x=some y → Due (index x) x y
  | left {p : Address} {x y a : Tree} : Live x → Due p x y →
      Due (false::p) (app x a) (app y a)
  | right {p : Address} {x y a : Tree} : Live a → Due p x y →
      Due (true::p) (app a x) (app a y)

theorem absent (h : Live x) (a : Tree) : root (app x a)=none :=
  LeftmostH.noRoot _ (by have d := h.wide;rw [ar];omega)

theorem Due.outer (h : Due p x y) : Outer p x y := by
  induction h with
  | head h => exact atHead h
  | left l _ ih => exact .left (absent l _) ih
  | right l _ ih => exact .right (absent l _) ih

theorem Due.cost (h : Due p x y) : Interleaved.Cost 1 x y := by
  induction h with
  | head h => exact Interleaved.head h
  | left l _ ih => exact ih.fork (Interleaved.unit _) l
  | right l _ ih => exact (Interleaved.unit _).fork ih l

theorem sameIndex (e : Rel (args x []) (args y [])) : index x=index y := by
  have len {l r : List Tree} (v : Rel l r) : l.length=r.length := by
    induction v with
    | nil => rfl
    | cons _ _ ih => simp only [List.length_cons,ih]
  unfold index
  rw [len e]

theorem Due.project (h : Due p x y) (e : Path x z) :
    Path y z ∨ ∃ t, Due p z t ∧ Path y t := by
  induction h generalizing z with
  | head h =>
    rcases Cone.splitPath e with r|⟨_,f,g⟩
    · obtain ⟨_,k,p⟩ := Beacon.pushH r h
      rw [sameIndex r]
      exact .inr ⟨_,.head k,p⟩
    · rw [h] at f; cases f; exact .inl g
  | left l _ ih =>
    obtain ⟨_,_,rfl,u,v⟩ := Fibre.apart l e
    rcases ih u with a|⟨_,k,r⟩
    · exact .inl (a.pair v)
    · exact .inr ⟨_,.left (l.down u) k,r.pair v⟩
  | right l _ ih =>
    obtain ⟨_,_,rfl,u,v⟩ := Fibre.apart l e
    rcases ih v with a|⟨_,k,r⟩
    · exact .inl (u.pair a)
    · exact .inr ⟨_,.right (l.down u) k,u.pair r⟩

/- Any outermost occurrence which remains present at a fixed
   position forever from i on must eventually be contracted there. -/
def WeakFair (f : Nat → Tree) :=
  (∀ i, Step (f i) (f (i+1))) ∧
  ∀ i p, (∀ j ≥ i, ∃ t, Outer p (f j) t) → ∃ j ≥ i, Outer p (f j) (f (j+1))

theorem WeakFair.path {f} (fair : WeakFair f) (h : i≤j) : Path (f i) (f j) :=
  Beacon.span (fun k => .more (fair.1 k) (.nil _)) h

theorem WeakFair.pays {f} (fair : WeakFair f) (d : Due p x y) (h : Path x (f i)) :
    ∃ j ≥ i, Path y (f j) := by
  classical
  by_cases e : ∃ j ≥ i, Path y (f j)
  · exact e
  have u (j) (v : i≤j) : ∃ t, Due p (f j) t ∧ Path y t :=
    (d.project (h.trans (fair.path v))).resolve_left (fun g => e ⟨j,v,g⟩)
  obtain ⟨j,v,g⟩ := fair.2 i p (by
    intro j v
    obtain ⟨_,k,_⟩ := u j v
    exact ⟨_,k.outer⟩)
  obtain ⟨_,k,a⟩ := u j v
  exact ⟨j+1,Nat.le.step v,(k.outer.unique g) ▸ a⟩

#print axioms Fixed50.Deadline.Outer.unique
#print axioms Fixed50.Deadline.Outer.step
#print axioms Fixed50.Deadline.extended
#print axioms Fixed50.Deadline.atHead
#print axioms Fixed50.Deadline.Due.outer
#print axioms Fixed50.Deadline.Due.cost
#print axioms Fixed50.Deadline.sameIndex
#print axioms Fixed50.Deadline.Due.project
#print axioms Fixed50.Deadline.WeakFair.path
#print axioms Fixed50.Deadline.WeakFair.pays
end Fixed50.Deadline
