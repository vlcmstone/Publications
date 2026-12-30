import F50ProjectStep

/- Keep the list of intermediate trees. Proof irrelevance of Path does
   not turn two schedules with the same endpoints into a single path. -/
namespace Fixed50.Projection
open Bare Relay Free Physical
open LeftmostH (Step)
open Relay.Focus (insert Schedule)
open Relay.Look (Label)
open Fixed50.View (W V target)
open Fixed50.PhysicalUnion (Published New atomic_W)
open Fixed50.FrontierProof (MapAt Ordered Pause)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {i : Bool} {z s r : Word} {e : Label n}
  {x y t a b : Tree} {l k : List Tree} {J K : List Word} {U : MapAt n}

inductive Walk : Tree → List Tree → Tree → Prop where
  | nil (x : Tree) : Walk x [] x
  | more {x y t : Tree} {l : List Tree} : Step x y → Walk y l t → Walk x (y::l) t

inductive Log (n : Nat) : Tree → List Tree → Tree → List Word → Prop where
  | nil (x : Tree) : Log n x [] x []
  | silent {x y t : Tree} {l : List Tree} {J : List Word} : Step x y → W n y=W n x → Log n y l t J → Log n x (y::l) t J
  | add {x y t : Tree} {l : List Tree} {s : Word} {J : List Word} : Step x y → New n x y s → Log n y l t J → Log n x (y::l) t (s::J)

theorem Log.walk (j : Log n x l t J) : Walk x l t := by
  induction j with
  | nil => exact .nil _
  | silent q _ _ ih | add q _ _ ih => exact .more q ih
theorem Walk.cost (g : Walk x l t) : Cube.Cost l.length x t := by
  induction g with
  | nil => exact .nil _
  | more a _ ih => exact .go a ih
theorem Log.path (j : Log n x l t J) : Path x t := j.walk.cost.forget

theorem Log.bound (j : Log n x l t J) : J.length≤l.length := by
  induction j with
  | nil => exact Nat.le_refl _
  | silent _ _ _ ih => exact Nat.le.step ih
  | add _ _ _ ih => exact Nat.succ_le_succ ih

theorem differs (a : New n x y s) (b : W n y=W n x) : False := by
  obtain ⟨e,j⟩ := a.1
  rw [b] at j
  exact a.2 ⟨e,j⟩

theorem Log.unique (h : Path (atInput p M z) x)
    (j : Log n x l t J) (k : Log n x l t K) : J=K := by
  induction j generalizing K with
  | nil => cases k; rfl
  | silent q a _ ih =>
    cases k with
    | silent _ _ g => exact ih (h.trans (.more q (.nil _))) g
    | add _ b _ => exact (differs b a).elim
  | add q a _ ih =>
    cases k with
    | silent _ b _ => exact (differs a b).elim
    | add _ b g =>
      rw [atomic_W h q a b,ih (h.trans (.more q (.nil _))) g]

theorem project (h : Path (atInput p M z) x) (q : Walk x l t) :
    ∃! J, Log n x l t J := by
  suffices v : ∃ J, Log n x l t J by
    obtain ⟨J,g⟩ := v
    exact ⟨J,g,fun _ e => Log.unique h e g⟩
  induction q with
  | nil => exact ⟨[],.nil _⟩
  | @more x y t l g _ ih =>
    have u : Path x y := .more g (.nil _)
    obtain ⟨J,f⟩ := ih (h.trans u)
    by_cases b : W n y=W n x
    · exact ⟨J,.silent g b f⟩
    · obtain ⟨s,a⟩ := changed h u b
      exact ⟨s::J,.add g a f⟩

theorem Log.schedule (h : Path (atInput p M z) x) (j : Log n x l t J) :
    Schedule (Numbering.normalized p M) (W n x) J (W n t) := by
  induction j with
  | nil => exact .endAt _
  | silent q a _ ih =>
    rw [← a]
    exact ih (h.trans (.more q (.nil _)))
  | add q a _ ih =>
    obtain ⟨s,i,c,rfl,d,b,u⟩ := single h q a
    have v := ih (h.trans (.more q (.nil _)))
    rw [u] at v
    exact .add d b v

theorem Log.append (a : Log n x l y J) (b : Log n y k t K) :
    Log n x (l++k) t (J++K) := by
  induction a with
  | nil => exact b
  | silent q e _ ih => exact .silent q e (ih b)
  | add q e _ ih => exact .add q e (ih b)

#print axioms Fixed50.Projection.Log.walk
#print axioms Fixed50.Projection.Walk.cost
#print axioms Fixed50.Projection.Log.path
#print axioms Fixed50.Projection.Log.bound
#print axioms Fixed50.Projection.differs
#print axioms Fixed50.Projection.Log.unique
#print axioms Fixed50.Projection.project
#print axioms Fixed50.Projection.Log.schedule
#print axioms Fixed50.Projection.Log.append
end Fixed50.Projection
