import RelayGuard

/- Record a specific contraction in its surrounding tree. The event predicate
   refers to a free step, not necessarily a head step of the entire term. -/
namespace Relay.Birth
open Bare Bare.Tree Free Boot Compile Markers
open LeftmostH (Step)
open Blocks (Version)
open Rows (Row rows)
open Projection (PartOf)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {a b c t u s f x y : Tree} {i : Nat} {v : Version}

def Owner (v : Version) (i : Nat) (a : Tree) :=
  ∃ h, a=app S h ∧ ((i=0 ∧ Path (BinaryShell.program (controller v)) h) ∨
    ∃ j ∈ rows, j.tag=i ∧ i ∈ marks ∧ Path (pen v j) h)

theorem Owner.next (k : Owner v i a) (e : Step a b) : Owner v i b := by
  obtain ⟨h,rfl,g⟩ := k
  cases e with
  | left _ d => cases d
  | right _ d =>
    refine ⟨_,rfl,?_⟩
    rcases g with ⟨z,p⟩|⟨j,m,w,n,p⟩
    · exact .inl ⟨z,p.trans (.more d (.nil _))⟩
    · exact .inr ⟨j,m,w,n,p.trans (.more d (.nil _))⟩

inductive Fired (i : Nat) (f x : Tree) : Tree → Tree → Prop where
  | here : Fired i f x (app (app (app S f) (marker i)) x) (app (app f x) (tail i x))
  | left {a b : Tree} (z) : Fired i f x a b → Fired i f x (app a z) (app b z)
  | right {a b : Tree} (z) : Fired i f x a b → Fired i f x (app z a) (app z b)

theorem Fired.actual (h : Fired i f x a b) : Step a b := by
  induction h with
  | here => exact .here _ _ _
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

def Born (v : Version) (s t : Tree) (i : Nat) (y : Tree) :=
  ∃ a b f x, Path s a ∧ Fired i f x a b ∧ Path b t ∧ Owner v i (app S f) ∧ Path x y

theorem Born.later (h : Born v s t i x) (e : Step t u) : Born v s u i x := by
  obtain ⟨a,b,f,z,p,k,q,r,w⟩ := h
  exact ⟨a,b,f,z,p,k,q.trans (.more e (.nil _)),r,w⟩

theorem Born.inside (h : Born v s t i x) (e : Step x y) : Born v s t i y := by
  obtain ⟨a,b,f,z,p,k,q,r,w⟩ := h
  exact ⟨a,b,f,z,p,k,q,r,w.trans (.more e (.nil _))⟩

def Track (v : Version) (B : Nat → Tree → Prop) : Tree → Prop
  | S => True
  | app a b => Track v B a ∧ Track v B b ∧
      (∀ i, b=marker i → Owner v i a) ∧ (∀ i, a=marker i → B i b)

variable {B D : Nat → Tree → Prop}
theorem map (h : Track v B a) (k : ∀ i x, B i x → D i x) : Track v D a := by
  induction a with
  | S => trivial
  | app a b ih jh =>
    exact ⟨ih h.1,jh h.2.1,h.2.2.1,fun i e => k i b (h.2.2.2 i e)⟩

theorem place (h : Track v B a) (p : PartOf a b) : Track v B b := by
  induction p with
  | self => exact h
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2.1

theorem transport (e : Step a b) (g : safe a) (h : Track v B a)
    (keep : ∀ i x y, B i x → Step x y → B i y)
    (emit : ∀ i f x, Fired i f x a b → Owner v i (app S f) → B i x) :
    Track v B b := by
  induction e with
  | here f g' x =>
    have nx : ∀ j, x ≠ marker j := by
      intro j k
      obtain ⟨z,w,_⟩ := h.2.2.1 j k
      cases w
    have ns (z : Tree) (j : Nat) : app z x ≠ marker j := by
      intro k
      cases g.2.2.2 j (app.inj k).2
    refine ⟨⟨h.1.1.2.1,h.2.1,fun j k => (nx j k).elim,?_⟩,
      ⟨h.1.2.1,h.2.1,fun j k => (nx j k).elim,?_⟩,
      fun j k => (ns _ j k).elim,fun j k => (ns _ j k).elim⟩
    · intro j k
      obtain ⟨z,w,_⟩ := h.1.1.2.2.1 j k
      cases w
    · intro j k
      subst g'
      exact emit j f x .here (h.1.2.2.1 j rfl)
  | left z e ih =>
    refine ⟨ih g.1 h.1 (fun i f x k => emit i f x (.left z k)),h.2.1,
      fun i w => (h.2.2.1 i w).next e,?_⟩
    intro i w
    subst_vars
    exact ((Lock.one (Boot.rigid i)).2 _ e).elim
  | right z e ih =>
    refine ⟨h.1,ih g.2.1 h.2.1 (fun i f x k => emit i f x (.right z k)),?_,
      fun i w => keep i _ _ (h.2.2.2 i w) e⟩
    intro i w
    subst_vars
    exact ((Lock.one (Boot.rigid i)).2 _ e).elim

theorem descend (p : Path a b) (start : Path s a) (g : safe a)
    (h : Track v (Born v s a) a) : Track v (Born v s b) b := by
  induction p with
  | nil => exact h
  | @more a c b e _ ih =>
    apply ih (start.trans (.more e (.nil _))) (Markers.closed e g)
    apply transport e g (map h (D:=Born v s c) (fun _ _ z => z.later e))
    · exact fun _ _ _ z d => z.inside d
    · exact fun _ f x d w => ⟨a,c,f,x,start,d,.nil _,w,.nil _⟩

theorem found (h : note a = some i) : i ∈ marks ∧ ∃ x, a=tail i x := by
  have p := List.mem_of_find?_eq_some h
  have q := List.find?_some h
  refine ⟨p,?_⟩
  unfold positive at q
  split at q
  · have k := of_decide_eq_true q
    subst_vars
    exact ⟨_,rfl⟩
  · contradiction

#print axioms Relay.Birth.Fired.actual
#print axioms Relay.Birth.transport
#print axioms Relay.Birth.descend
#print axioms Relay.Birth.found
end Relay.Birth
