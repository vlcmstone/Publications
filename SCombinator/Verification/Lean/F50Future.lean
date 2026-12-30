import F50Checked

/- A response contract with no mention of construction history. The guard
   at an address is required only when all preceding guards have failed.
   After an enabled successful guard *every* legal edge is covered. -/
namespace Fixed50.Future
open Bare Relay Boundaries Physical
open Machine (Eval)
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

def Silent (s : Config) (a : List Line) : Prop :=
  ∀ j ∈ a, enabled j s = false

def Asked (s : Config) (r : List Tree) : Prop :=
  ∀ {a : List Line} {i : Line} {t : List Line}, rows = a ++ i::t → Silent s a →
    i.probe = 0 → ∃ o, Eval (question i (address t)) [] r (enabled i s) o

structure Choice (s : Config) (i : Line) (e : Action) : Prop where
  reached : ∃ a t, rows = a ++ i::t ∧ Silent s a
  guard : enabled i s = true
  edge : e ∈ i.edges
  legal : allowed e s = true

inductive Extends (s : Config) (r : List Tree) : Config → List Tree → Prop where
  | here : Extends s r s r
  | more {u w i e} : Extends s r u w → Choice u i e →
      Extends s r (update i e u) (addition i.phase e ++ w)

def Ready (s : Config) (r : List Tree) :=
  ∀ {u w}, Extends s r u w → Asked u w

def Closed (R : Config → List Tree → Prop) : Prop :=
  ∀ {s r}, R s r → Asked s r ∧
    ∀ {i e}, Choice s i e → R (update i e s) (addition i.phase e ++ r)

variable {s u v : Config} {r w l : List Tree} {i : Line} {e : Action}

theorem concat (a : Extends s r u w) (b : Extends u w v l) : Extends s r v l := by
  induction b with
  | here => exact a
  | more _ g ih => exact .more ih g

theorem closed : Closed Ready := by
  intro s r h
  refine ⟨h .here,?_⟩
  intro i e d t y g
  exact h (concat (.more .here d) g)

theorem greatest {R : Config → List Tree → Prop} (d : Closed R)
    (h : R s r) : Ready s r := by
  intro u w a
  have g : R u w := by
    induction a with
    | here => exact h
    | more _ k ih => exact (d ih).2 k
  intro a₁ i l e f j
  exact (d g).1 e f j

theorem unfoldReady : Ready s r ↔ Asked s r ∧
    ∀ {i e}, Choice s i e → Ready (update i e s) (addition i.phase e ++ r) := by
  refine ⟨fun h => closed h,?_⟩
  rintro ⟨g,f⟩
  let R : Config → List Tree → Prop := fun u w => (u=s ∧ w=r) ∨ Ready u w
  have d : Closed R := by
    intro u w h
    rcases h with ⟨rfl,rfl⟩|k
    · exact ⟨g,fun p => Or.inr (f p)⟩
    · exact ⟨(closed k).1,fun p => Or.inr ((closed k).2 p)⟩
  intro u w a
  exact greatest d (Or.inl ⟨rfl,rfl⟩) a

theorem ordinary (h : Correct s r) : Asked s r :=
  fun d _ k => h d k

theorem writers : Writes := fun i h e g =>
  (Fixed50.Grid.cover Fixed50.Grid.allPaid i h e g).1

/-- Only Store is needed before installing one legal layer. The current
    phase questions need not have been tested to derive the next ones. -/
theorem install (h : Store s r) (g : Choice s i e) :
    Store (update i e s) (addition i.phase e ++ r) ∧
    Correct (update i e s) (addition i.phase e ++ r) := by
  obtain ⟨a,t,d,_⟩ := g.reached
  have mem : i ∈ rows := by rw [d];simp
  obtain ⟨p,q⟩ := updated h g.guard g.edge g.legal
  have f := (Fixed50.Grid.cover Fixed50.Grid.allPaid i mem e g.edge).2
  constructor
  · unfold Store
    rw [p]
    exact fun j z => Access.forward (q j z) (f.1 j z)
  · intro l b u d k
    refine verify (w:=addition i.phase e) ?_ q (safeUpdate g.legal) d k
    rw [p]
    exact f.2

theorem supported : Closed (fun s r => Store s r ∧ Asked s r) := by
  intro s r h
  refine ⟨h.2,?_⟩
  intro i e g
  have z := install h.1 g
  exact ⟨z.1,ordinary z.2⟩

theorem ready (h : Store s r) (g : Asked s r) : Ready s r :=
  greatest supported ⟨h,g⟩

theorem initial (p z : Word) : Ready (start p z) (data (channel p z)) := by
  have h := Fixed50.Initial.init Fixed50.Grid.initialQuestions _ (positive p z)
  intro u w d
  exact ready h.1 (ordinary h.2) d

theorem anyHistory (h : History s r) : Ready s r := by
  obtain ⟨a,b⟩ := history (Fixed50.Initial.init Fixed50.Grid.initialQuestions)
    Fixed50.Grid.laws.2.2 h
  exact ready a (ordinary b)

theorem branch {a t : List Line} (d : rows = a ++ i::t)
    (g : Silent s a) (k : enabled i s = true) (m : e ∈ i.edges) (v : allowed e s = true)
    (h : Ready s r) : Ready (update i e s) (addition i.phase e ++ r) :=
  (closed h).2 ⟨⟨a,t,d,g⟩,k,m,v⟩

#print axioms Fixed50.Future.concat
#print axioms Fixed50.Future.closed
#print axioms Fixed50.Future.greatest
#print axioms Fixed50.Future.unfoldReady
#print axioms Fixed50.Future.ordinary
#print axioms Fixed50.Future.writers
#print axioms Fixed50.Future.install
#print axioms Fixed50.Future.supported
#print axioms Fixed50.Future.ready
#print axioms Fixed50.Future.initial
#print axioms Fixed50.Future.anyHistory
#print axioms Fixed50.Future.branch
end Fixed50.Future
