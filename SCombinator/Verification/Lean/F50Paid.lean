import F50Cylinder
import F50Prime

/- A paid head consumes all three operands as they stand. The external
   arguments may move, but neither new arm may move in the same family. -/
namespace Fixed50.PhysicalUnion
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.FrontierProof (Young)
open Fixed50.Residue (Ink Col Stable Parallel)
open Fixed50.Backwards (Kept)
open Relay.Fibre (Live)
open Contract (chain)
open LeftmostH (ar)
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t f g : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {ids : List Nat} {d : Level}
open Fixed50.Cube (Mask)
variable {v : Mask → Tree} {colors : List Nat} {m : Mask}

def red (f g x : Tree) := app (app (app S f) g) x
theorem redStep (f g x : Tree) (r : List Tree) :
    H (chain (red f g x) r)=some (duo (app f x) (app g x) r) :=
  (Growth.delta (u:=red f g x) (v:=app (app f x) (app g x)) rfl r).1

theorem peelOne (p : Ink (red f g x) v colors) (m : Mask) :
    Col (red f g x) (v m) ∨ v m=app (app f x) (app g x) := by
  unfold red at *
  cases p with
  | coin j =>
    cases a : m j
    · left; simp only [a,Bool.false_eq_true,ite_false];exact same _
    · right;simp [a]
  | fork i k =>
    cases i with
    | fork j b =>
      cases j with
      | fork q a =>
        cases q
        exact .inl (.cons (a.path m) (.cons (b.path m) (.cons (k.path m) .nil)))

theorem peel (a : 3≤ar x) (p : Ink (chain x l) v colors) (m : Mask) :
    ∃ b t w, Ink x b t ∧ Rel l w ∧ v m=chain (b m) w := by
  induction l generalizing x v colors with
  | nil => exact ⟨_,_,[],p,.nil,rfl⟩
  | cons u l ih =>
    obtain ⟨k,d,w,g,q,e⟩ := ih (x:=app x u) (by rw [ar];omega) p
    cases g with
    | coin => simp [ar] at a
    | fork i j => exact ⟨_,_,_::w,i,.cons (j.path m) q,e⟩

theorem slide {l' : List Tree} (h : Col x y) (r : Rel l l') : Col (chain x l) (chain y l') := by
  induction r generalizing x y with
  | nil => exact h
  | cons p _ ih => exact ih (Residue.extend h p)

theorem literal (h : Parallel (chain (red f g x) l) y) :
    Col (chain (red f g x) l) y ∨
    ∃ r, Rel l r ∧ y=duo (app f x) (app g x) r := by
  obtain ⟨v,d,m,k,rfl⟩ := h
  obtain ⟨b,t,w,o,q,e⟩ := peel (x:=red f g x) (l:=l) (Nat.le_refl 3) k m
  rw [e]
  rcases peelOne o m with r|r
  · exact .inl (slide r q)
  · rw [r];exact .inr ⟨_,q,rfl⟩

theorem pathOf (h : Col x y) : Path x y := by
  have p := under (Path.nil S) h
  have a : chain S (args x [])=x := Contract.build x []
  have b : chain S (args y [])=y := Contract.build y []
  rw [a,b] at p
  exact p

theorem stableMount (g : Mount (duo a b l) a b l) (h : Rel l r) :
    Mount (duo a b r) a b r := by
  refine ⟨rfl,g.2.1,?_⟩
  intro w q f t
  rw [g.2.2 _ (Cone.compose h q),g.2.2 _ h]

theorem closed (m : Mount (duo (app f x) (app g x) l) (app f x) (app g x) l)
    (k : Col (chain (red f g x) l) y) :
    ¬Clear y ∧ arms (Relay.Look.scan y).2=none := by
  obtain ⟨u,t,rfl,i,j⟩ := SignalPath.split (x:=red f g x) (l:=l) k
  have eq : chain S (args u [])=u := Contract.build u []
  generalize args u []=d at eq i
  change Rel [f,g,x] d at i
  cases i with
  | @cons _ e _ _ a b =>
    cases b with
    | @cons _ h _ _ b c =>
      cases c with
      | @cons _ v _ _ c d =>
        cases d
        subst u
        change ¬Clear (duo (app (app S e) h) v t) ∧
          arms (Relay.Look.scan (duo (app (app S e) h) v t)).2=none
        unfold Clear
        rw [m.2.2 _ j]
        exact ⟨(fun q => by cases q.1),rfl⟩

def Shut (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n) (y : Tree) :=
  ∃ f g x l, y=chain (red f g x) l ∧
    Mount (duo (app f x) (app g x) l) (app f x) (app g x) l ∧
    Young p M c false (app f x) ∧ Young p M c true (app g x)

theorem Shut.descent (h : Shut p M c y) (k : Path y t) :
    ¬Clear t ∧ (Opened t → ∀ u, Path t u → Opened u) := by
  obtain ⟨f,g,a,l,rfl,j,_⟩ := h
  rcases Cone.splitPath k with r|⟨b,e,q⟩
  · obtain ⟨w,d⟩ := closed j r
    refine ⟨w,?_⟩
    rintro ⟨_,_,f⟩
    rw [d] at f
    contradiction
  · rw [redStep] at e
    cases e
    exact ⟨Ready.stop (.inr (.inl (j.stays t q))),fun _ _ d => j.stays _ (q.trans d)⟩

theorem Shut.columns (h : Shut p M c y) : Stable y Opened := by
  obtain ⟨f,g,a,l,rfl,j,_⟩ := h
  rintro t (rfl|e) v k
  · obtain ⟨_,u⟩ := closed j k
    obtain ⟨_,v⟩ := closed j (y:=chain (red f g a) l) (same _)
    simp [Opened,u,v]
  · rw [redStep] at e
    cases e
    exact iff_of_true (j.stays _ (pathOf k)) ⟨_,_,j.read⟩

theorem Shut.unpaid (h : Shut p M c y) : ¬ Opened y := by
  obtain ⟨f,g,a,l,rfl,j,_⟩ := h
  obtain ⟨_,u⟩ := closed j (y:=chain (red f g a) l) (same _)
  simp [Opened,u]

theorem Shut.paid (h : Shut p M c y) (k : Parallel y t) (v : Opened t) :
    ∃ a b l, Mount t a b l ∧ Young p M c false a ∧ Young p M c true b := by
  obtain ⟨f,g,a,l,rfl,j,u,w⟩ := h
  rcases literal k with e|⟨_,q,rfl⟩
  · obtain ⟨_,_,h⟩ := v
    rw [(closed j e).2] at h
    contradiction
  · exact ⟨_,_,_,stableMount j q,u,w⟩

#print axioms Fixed50.PhysicalUnion.redStep
#print axioms Fixed50.PhysicalUnion.peelOne
#print axioms Fixed50.PhysicalUnion.peel
#print axioms Fixed50.PhysicalUnion.slide
#print axioms Fixed50.PhysicalUnion.literal
#print axioms Fixed50.PhysicalUnion.pathOf
#print axioms Fixed50.PhysicalUnion.stableMount
#print axioms Fixed50.PhysicalUnion.closed
#print axioms Fixed50.PhysicalUnion.Shut.descent
#print axioms Fixed50.PhysicalUnion.Shut.columns
#print axioms Fixed50.PhysicalUnion.Shut.unpaid
#print axioms Fixed50.PhysicalUnion.Shut.paid
end Fixed50.PhysicalUnion
