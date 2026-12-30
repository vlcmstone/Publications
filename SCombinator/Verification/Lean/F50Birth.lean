import F50Guard
import RelayBirth

/- The physical owner refers to this controller, not an S0 instance.
   Reuse Fired unchanged, including its contraction in any free context. -/
namespace Fixed50.Birth
open Bare Bare.Tree Free Relay Physical Markers
open Relay.Boot (marker)
open Relay.Birth (Fired)
open Relay.Compile (marks)
open LeftmostH (Step)
open Relay.Projection (PartOf)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {a b c t u s f x y : Tree} {i : Nat}

def Owner (i : Nat) (a : Tree) :=
  ∃ h, a=app S h ∧ ((i=0 ∧ Path (BinaryShell.program controller) h) ∨
    ∃ j ∈ rows, j.tag=i ∧ i ∈ marks ∧ Path (pen j) h)

theorem Owner.next (k : Owner i a) (e : Step a b) : Owner i b := by
  obtain ⟨h,rfl,g⟩ := k
  cases e with
  | left _ d => cases d
  | right _ d =>
    refine ⟨_,rfl,?_⟩
    rcases g with ⟨z,p⟩|⟨j,m,w,n,p⟩
    · exact .inl ⟨z,p.trans (.more d (.nil _))⟩
    · exact .inr ⟨j,m,w,n,p.trans (.more d (.nil _))⟩

def Born (s t : Tree) (i : Nat) (y : Tree) :=
  ∃ a b f x, Path s a ∧ Fired i f x a b ∧ Path b t ∧ Owner i (app S f) ∧ Path x y

theorem Born.later (h : Born s t i x) (e : Step t u) : Born s u i x := by
  obtain ⟨a,b,f,z,p,k,q,r,w⟩ := h
  exact ⟨a,b,f,z,p,k,q.trans (.more e (.nil _)),r,w⟩

theorem Born.inside (h : Born s t i x) (e : Step x y) : Born s t i y := by
  obtain ⟨a,b,f,z,p,k,q,r,w⟩ := h
  exact ⟨a,b,f,z,p,k,q,r,w.trans (.more e (.nil _))⟩

def Track (B : Nat → Tree → Prop) : Tree → Prop
  | S => True
  | app a b => Track B a ∧ Track B b ∧
      (∀ i, b=marker i → Owner i a) ∧ (∀ i, a=marker i → B i b)

variable {B D : Nat → Tree → Prop}
theorem map (h : Track B a) (k : ∀ i x, B i x → D i x) : Track D a := by
  induction a with
  | S => trivial
  | app a b ih jh =>
    exact ⟨ih h.1,jh h.2.1,h.2.2.1,fun i e => k i b (h.2.2.2 i e)⟩

theorem place (h : Track B a) (p : PartOf a b) : Track B b := by
  induction p with
  | self => exact h
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2.1

theorem transport (e : Step a b) (g : safe a) (h : Track B a)
    (keep : ∀ i x y, B i x → Step x y → B i y)
    (emit : ∀ i f x, Fired i f x a b → Owner i (app S f) → B i x) :
    Track B b := by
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
    (h : Track (Born s a) a) : Track (Born s b) b := by
  induction p with
  | nil => exact h
  | @more a c b e _ ih =>
    apply ih (start.trans (.more e (.nil _))) (Markers.closed e g)
    apply transport e g (map h (D:=Born s c) (fun _ _ z => z.later e))
    · exact fun _ _ _ z d => z.inside d
    · exact fun _ f x d w => ⟨a,c,f,x,start,d,.nil _,w,.nil _⟩

#print axioms Fixed50.Birth.Owner.next
#print axioms Fixed50.Birth.transport
#print axioms Fixed50.Birth.descend
end Fixed50.Birth
