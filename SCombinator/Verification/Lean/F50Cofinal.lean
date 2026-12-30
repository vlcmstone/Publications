import F50Direct
import RelaySweep
import F50Deadline

/- No residual injectivity, and no law for parallel publication is needed.
   For a finite bound it suffices to realize one address at a time and
   join finitely many reducts. -/
namespace Fixed50.Journal
open Bare Bare.Tree Relay Physical Free
open Relay.Look (arms scan spot Label walk)
open Relay.Service (duo)
open Fixed50.Deadline (Plan tour)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {data : Word}
  {c : Tape.Cfg n} {ids : List Nat} {x y z a b : Tree}
  {N : Nodes n} {s : Word} {label : Label n}

def follow (p : Fin n) (c : Tape.Cfg n) (s : Word) (x : Tree) :=
  match spot p c x with
  | none => none
  | some (.inl w) => Look.terminal c w s
  | some (.inr d) => walk p s d x

theorem reach (law : Laws N p M data) (g : N c ids x)
    (e : Forest.source M s c=some label) :
    ∃ y, Plan x y ∧ walk p s c y=some label := by
  induction s generalizing c ids x with
  | nil => exact ⟨_,⟨0,.nil _⟩,e⟩
  | cons i s ih =>
    obtain ⟨k,u,r,j,o,b,f⟩ := law.focus g
    have lift (y : Tree) (h : Plan (Gate.arm i u) y) (a : follow p c s y=some label) :
        ∃ z, Plan x z ∧ walk p (i::s) c z=some label := by
      cases i with
      | false =>
        have v := SignalPath.stuck ((productive false u).down h.path) k b o (same r) (Gate.arm true u)
        refine ⟨duo y (Gate.arm true u) r,
          (tour j).trans ((h.left (productive false u) (Gate.arm true u)).extra
            ((productive false u).ap (Gate.arm true u)) r),?_⟩
        rw [walk,v.2.1]
        exact a
      | true =>
        have v := SignalPath.stuck (productive false u) k b o (same r) y
        refine ⟨duo (Gate.arm false u) y r,
          (tour j).trans ((h.right (Gate.arm false u) (productive false u)).extra
            ((productive false u).ap (Gate.arm true u)) r),?_⟩
        rw [walk,v.2.1]
        exact a
    have arm := f i
    unfold Arm at arm
    rw [Forest.source.eq_def] at e
    dsimp only at e
    cases t : M i c.q c.a with
    | none =>
      rw [t] at arm e
      obtain ⟨z,h,q⟩ := arm
      apply lift z (tour h)
      rw [follow,Look.stopped (p:=p) (c:=c) (done q)]
      cases s with
      | nil => exact e
      | cons => contradiction
    | some act =>
      obtain ⟨d,v,w⟩ := act
      rw [t] at arm e
      obtain ⟨z,h,q⟩ := arm
      obtain ⟨y,d₁,m⟩ := ih q e
      apply lift y ((tour h).trans d₁)
      rw [follow,SignalPath.edit (c:=c) (inspect law q d₁.path).1]
      exact m

theorem boot (w : Word) : Plan (seed w) (Contract.chain (Safety.core w) (Screen.extra w)) := by
  let p := controller
  let d := Safety.body w
  have a : H (Boot.seed p d)=some (app (BinaryShell.seed p d) (Boot.pad d)) := rfl
  have b : H (app (BinaryShell.seed p d) (Boot.pad d))=
      some (app (BinaryShell.mid p d) (Boot.pad d)) := rfl
  have c : H (app (BinaryShell.mid p d) (Boot.pad d))=
      some (app (app (BinaryShell.core p d) (BinaryShell.residue p d)) (Boot.pad d)) := rfl
  exact ⟨3,.cons (.head a) (.cons (.head b) (.cons (.head c) (.nil _)))⟩

theorem realized (law : Renamed N p M data) (e : View.target p M data s=some label) :
    ∃ y, Plan (atInput p M data) y ∧ View.V n y s=some label := by
  unfold Renamed at law
  rw [View.target,← Numbering.atRoot] at e
  obtain ⟨x,j,q⟩ := law.start
  obtain ⟨y,h,t⟩ := reach law q e
  let w := channel (file (ROM.zero p) (Numbering.normalized p M)) data
  have f : Plan (atInput p M data) (Contract.chain y (Screen.extra w)) := by
    rw [View.normalized]
    exact (boot w).trans (((tour j).trans h).extra ((active law q).up j.old.path) _)
  refine ⟨_,f,?_⟩
  rw [View.knows f.path,Screen.walkExtra (w:=w) (same _)]
  exact t

def Agree (p : Fin n) (M : ROM.Machine n) (data : Word) (x : Tree) (s : Word) :=
  View.V n x s=View.target p M data s ∧ View.W n x s=View.target p M data s

theorem destination (law : Renamed N p M data) (s : Word) :
    ∃ y, Plan (atInput p M data) y ∧ ∀ z, Path y z → Agree p M data z s := by
  cases t : View.target p M data s with
  | none =>
    refine ⟨_,⟨0,.nil _⟩,?_⟩
    intro z f
    unfold Agree
    rw [t]
    constructor
    · cases e : View.V n z s with
      | none => rfl
      | some v => have a := (direct law f (.nil _) e).1;rw [t] at a;contradiction
    · cases e : View.W n z s with
      | none => rfl
      | some v => have a := (promoted law f (.nil _) e).1;rw [t] at a;contradiction
  | some v =>
    obtain ⟨a,u,e⟩ := realized law t
    refine ⟨a,u,?_⟩
    intro z f
    have read := (direct law u.path f e).2
    exact ⟨read.trans t.symm,(contains law (u.path.trans f) s v read).trans t.symm⟩

theorem extend (law : Renamed N p M data) (h : Path (atInput p M data) x) (s : Word) :
    ∃ y, Path x y ∧ ∀ z, Path y z → Agree p M data z s := by
  obtain ⟨a,u,e⟩ := destination law s
  obtain ⟨b,j,q⟩ := Diamond.confluence h u.path
  exact ⟨b,j,fun _ f => e _ (q.trans f)⟩

theorem together (law : Renamed N p M data) (k : Nat) (addr : Word → Word)
    (h : Path (atInput p M data) x) :
    ∃ y, Path x y ∧ ∀ z, Path y z → ∀ s : Word, s.length≤k → Agree p M data z (addr s) := by
  induction k generalizing addr x with
  | zero =>
    obtain ⟨_,d,t⟩ := extend law h (addr [])
    refine ⟨_,d,?_⟩
    intro z f s e
    cases s with
    | nil => exact t z f
    | cons => simp at e
  | succ k ih =>
    obtain ⟨_,d,t⟩ := extend law h (addr [])
    obtain ⟨_,a,u⟩ := ih (fun s => addr (false::s)) (h.trans d)
    obtain ⟨_,b,v⟩ := ih (fun s => addr (true::s)) (h.trans (d.trans a))
    refine ⟨_,d.trans (a.trans b),?_⟩
    intro z f s e
    cases s with
    | nil => exact t _ (a.trans (b.trans f))
    | cons i s =>
      have j : s.length≤k := Nat.le_of_succ_le_succ e
      cases i
      · exact u _ (b.trans f) s j
      · exact v _ f s j

theorem cofinal (law : Renamed N p M data) (k : Nat) {g : Nat → Tree}
    (h : Path (atInput p M data) (g 0)) (co : Views.Cofinal g) :
    ∃ j, ∀ i, j≤i → ∀ s : Word, s.length≤k → Agree p M data (g i) s := by
  obtain ⟨y,d,t⟩ := together law k id h
  obtain ⟨j,f⟩ := co.2 y d
  exact ⟨j,fun _ e => t _ (f.trans (Beacon.span co.1 e))⟩

theorem develop (law : Renamed N p M data) (k : Nat) (h : Path (atInput p M data) x) :
    ∃ j, ∀ i, j≤i → ∀ s : Word, s.length≤k → Agree p M data (Diamond.stages x i) s :=
  cofinal law k (g:=Diamond.stages x) h (Diamond.cofinal x)

#print axioms Fixed50.Journal.reach
#print axioms Fixed50.Journal.boot
#print axioms Fixed50.Journal.realized
#print axioms Fixed50.Journal.destination
#print axioms Fixed50.Journal.extend
#print axioms Fixed50.Journal.together
#print axioms Fixed50.Journal.cofinal
#print axioms Fixed50.Journal.develop
end Fixed50.Journal
