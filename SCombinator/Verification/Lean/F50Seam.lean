import RelayShelter

/- An observable inverse of the product decomposition of a live head,
   its argument and its trailing list. It does not need the length of
   that list or any classification of arguments inside the live head. -/
namespace Fixed50.Seam
open Bare Bare.Tree Relay Free
open Contract (chain)
open Beacon (flag)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

structure Pieces where
  clock : Tree
  carrier : Tree
  notes : List Tree

def assemble (a : Pieces) :=
  chain a.clock (flag :: Start.request a.carrier :: a.notes)

def Valid (a : Pieces) := Fibre.Live a.clock ∧ flag ∉ a.notes
def Below (a b : Pieces) :=
  Path a.clock b.clock ∧ Path a.carrier b.carrier ∧ Rel a.notes b.notes

/-- Walk from the outside inward. At the first flag encountered, check
    the request immediately to its right. No fixed numerical offset. -/
def parse (u : Tree) : List Tree → Option Pieces
  | app (app S S) z :: r => some ⟨u,z,r⟩
  | _ => none

def seek : Tree → List Tree → Option Pieces
  | S, _ => none
  | app f x, r => if x = flag then parse f r else seek f (x :: r)
def inspect (x : Tree) := seek x []

variable {a b : Pieces} {x y t : Tree} {l r : List Tree}

theorem parseSound (h : parse x r = some b) :
    chain (app x flag) r = assemble b := by
  unfold parse at h
  split at h
  · cases h
    rfl
  · contradiction

theorem seekSound (h : seek t r = some b) : chain t r = assemble b := by
  induction t generalizing r with
  | S => contradiction
  | app f z ih _ =>
    rw [seek] at h
    by_cases q : z = flag
    · subst z
      rw [ite_eq_left rfl] at h
      exact parseSound h
    · rw [ite_eq_right q] at h
      exact ih h

theorem sound (h : inspect x = some b) : x = assemble b :=
  seekSound (t:=x) (r:=[]) h

theorem pass (e : flag ∉ l) (x : Tree) (r : List Tree) :
    seek (chain x l) r = seek x (l ++ r) := by
  induction l generalizing x with
  | nil => rfl
  | cons u l ih =>
    have g : u ≠ flag := fun h => e (List.mem_cons.mpr (.inl h.symm))
    have f : flag ∉ l := fun h => e (List.mem_cons_of_mem u h)
    change seek (chain (app x u) l) r = _
    rewrite [ih (x:=app x u) f,seek,ite_eq_right g,List.cons_append]; rfl

theorem inverse (e : flag ∉ a.notes) : inspect (assemble a) = some a := by
  change seek (chain (app (app a.clock flag) (Start.request a.carrier)) a.notes) [] = _
  rw [pass e,List.append_nil]
  have no : Start.request a.carrier ≠ flag := by intro h; cases h
  rewrite [seek,ite_eq_right no,seek,ite_eq_left rfl]; rfl

theorem unique (g : flag ∉ a.notes) (h : flag ∉ b.notes)
    (e : assemble a = assemble b) : a = b :=
  Option.some.inj ((inverse g).symm.trans ((congrArg inspect e).trans (inverse h)))

theorem unbox (h : Path (Start.request x) y) :
    ∃ z, y = Start.request z ∧ Path x z := by
  obtain ⟨u,z,rfl,p,q⟩ := Shield.pair h
  exact ⟨z,by rewrite [Shield.fixed p]; rfl,q⟩

theorem noFlag (e : flag ∉ l) (f : Rel l r) : flag ∉ r :=
  fun h => e ((Beacon.transport f 0).mpr h)

theorem valid (g : Valid a) (h : Below a b) : Valid b :=
  ⟨g.1.down h.1,noFlag g.2 h.2.2⟩

theorem realize (h : Below a b) : Path (assemble a) (assemble b) :=
  under h.1 (.cons (.nil flag) (.cons ((Path.nil OutputGuard.T).pair h.2.1) h.2.2))

theorem inverseOn (v z : Tree) {r : List Tree} (e : flag ∉ r) :
    inspect (chain v (flag :: Start.request z :: r)) = some ⟨v,z,r⟩ :=
  inverse (a:=⟨v,z,r⟩) e

theorem separate (g : Valid a) (h : Path (assemble a) t) :
    ∃ b, Below a b ∧ t = assemble b ∧ inspect t = some b := by
  obtain ⟨v,d,rfl,p,q⟩ :=
    Fibre.separate (r:=flag :: Start.request a.carrier :: a.notes) g.1 h
  cases q with
  | cons e f =>
    have eq := (Beacon.rigid e).mp rfl
    subst_vars
    cases f with
    | cons j k =>
      obtain ⟨z,rfl,u⟩ := unbox j
      refine ⟨⟨v,z,_⟩,⟨p,u,k⟩,rfl,?_⟩
      exact inverseOn v z (noFlag g.2 k)

theorem exactOrder (g : Valid a) (h : flag ∉ b.notes) :
    Path (assemble a) (assemble b) ↔ Below a b := by
  refine ⟨fun p => ?_,realize⟩
  obtain ⟨c,q,_,e⟩ := separate g p
  have v := Option.some.inj ((inverse h).symm.trans e)
  exact v.symm ▸ q

theorem exactCone (g : Valid a) :
    Path (assemble a) t ↔ ∃! b, Below a b ∧ t = assemble b := by
  constructor
  · intro h
    obtain ⟨b,j,e,_⟩ := separate g h
    exact ⟨b,⟨j,e⟩,fun c k =>
      unique (valid g k.1).2 (valid g j).2 (k.2.symm.trans e)⟩
  · rintro ⟨b,⟨j,rfl⟩,_⟩
    exact realize j

theorem localRead {w : List Bool} (k : Lock.Notes a.notes w)
    (h : Below a b) : Lock.read b.notes = w :=
  Lock.stable k h.2.2

#print axioms Fixed50.Seam.parseSound
#print axioms Fixed50.Seam.seekSound
#print axioms Fixed50.Seam.sound
#print axioms Fixed50.Seam.pass
#print axioms Fixed50.Seam.inverse
#print axioms Fixed50.Seam.unique
#print axioms Fixed50.Seam.unbox
#print axioms Fixed50.Seam.noFlag
#print axioms Fixed50.Seam.valid
#print axioms Fixed50.Seam.realize
#print axioms Fixed50.Seam.separate
#print axioms Fixed50.Seam.exactOrder
#print axioms Fixed50.Seam.exactCone
#print axioms Fixed50.Seam.localRead
end Fixed50.Seam
