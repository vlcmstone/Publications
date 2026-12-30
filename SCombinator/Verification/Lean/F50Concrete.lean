import F50Seams

/- Instantiation on the unique physical construction, using a local
   parent at side entries and the true initial configuration at the top. -/
namespace Fixed50.PhysicalUnion
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.FrontierProof (Children Young direct)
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
open Fixed50.Residue (Cylinder)
variable {k : Place n}

theorem inactive (h : arms (Relay.Look.scan x).2=none) :
    ¬ ∃ e, k.read p x (i::s)=some e := by
  cases k with
  | start c => simp [Place.read,direct,walk,h]
  | arm c b =>
    cases t : spot p c x with
    | none => simp [Place.read,side,t]
    | some e => cases e <;> simp [Place.read,side,t,Look.terminal,walk,h]

theorem blank (q : Promise (Children p M) x) (g : Young p M c i x) (s : Word) :
    ¬ Present p (.arm c i) x s := by
  rw [material (g.2.2.still q)]
  simp [Place.read,side,g.2.1]

theorem paidFresh (g : Valid p M k x) (h : Seek x y) (d : ¬ Opened y)
    (q : Path x t) (f : Seek t u) (j : Parallel y u) (o : Opened u) :
    Present p k t [] ∧ ∀ b s, ¬ Present p k t (b::s) := by
  obtain ⟨v',d',m',ink,rfl⟩ := j
  have path := ink.path m'
  rcases g.source.arrive h with fin|⟨a,⟨_,_,_,b,_⟩|r⟩
  · exact ((fin _ path).2 o).elim
  · exact (d ⟨_,_,b.read⟩).elim
  · obtain ⟨u,v,l,m,u₀,v₀⟩ := r.paid ⟨v',d',m',ink,rfl⟩ o
    obtain ⟨p₀,p₁⟩ := FrontierProof.Fixed.parts (g.promise.down (q.trans f.path)) m
    have u' := u₀.2.2.still p₀
    have v' := v₀.2.2.still p₁
    have b := pairRead (g.promise.1.down q) f m
      (show Aligned p M k _ from fun _ z => a _ (path.trans z)) u' v'
    refine ⟨b.1,?_⟩
    intro bit s
    cases bit
    · exact fun present => blank p₀ u₀ s ((b.2.1 s).mp present)
    · exact fun present => blank p₁ v₀ s ((b.2.2 s).mp present)

theorem fresh (g : Valid p M k x) (h : Seek x y) (d : ¬ Opened y)
    (q : Path x t) (f : Seek t u) (j : Parallel y u) :
    (Present p k t [] ↔ Now p k t ∨ Opened u) ∧ (∀ b s, ¬Present p k t (b::s)) := by
  cases z : arms (Relay.Look.scan u).2 with
  | none =>
    have off : ¬ Opened u := by simp [Opened,z]
    have w := Patch.still f z
    constructor
    · rw [material w,or_iff_left off]
      rfl
    · intro b s
      rw [material w]
      exact inactive (Early.idle f z)
  | some e =>
    obtain ⟨a,b⟩ := e
    have o : Opened u := ⟨a,b,z⟩
    obtain ⟨r,l⟩ := paidFresh g h d q f j o
    exact ⟨iff_of_true r (.inr o),l⟩

def physical (p : Fin n) (M : ROM.Machine n) : Cylinder (Place n) where
  valid := Valid p M
  read := Present p
  directAt := Now p
  next := Place.child M
  kept := fun g => g.kept
  search := fun g => g.promise.1
  finalAt := fun g h q => g.source.ends h q
  columns := fun g => g.source.columns
  retain := fun g q v => (g.source.down q).preserve v
  gate := fun g s k => (g.source.blocked s k).1
  fixedGate := fun g s k q v => (g.source.blocked s k).2 _ _ q v
  fresh := fun g => fresh g
  armsAt := fun g s j => (exposed g s j).2.2
  paired := fun g s j e q a b z f => paired g s j e q a b z f

def first (p : Fin n) (z : Word) := Place.start (Contract.input (ROM.zero p) z)
theorem init (h : Path (atInput p M z) x) :
    Valid (ROM.zero p) (Numbering.normalized p M) (first p z) x := by
  rw [View.normalized] at h
  exact ⟨Backwards.start _ h, Journal.site (Screen.instanceOf _ _ _) (.start h),
    (routeRoot _ _ _).down h⟩

theorem agree (h : Path (atInput p M z) x) (s : Word) :
    Present (ROM.zero p) (first p z) x s ↔ ∃ e, View.W n x s=some e := by
  obtain ⟨_,f,_⟩ := Sites.canonical (Screen.localLaw p M z) h
  rw [material f,View.equal h f,View.knows (h.trans f.path)]
  rfl

#print axioms Fixed50.PhysicalUnion.inactive
#print axioms Fixed50.PhysicalUnion.blank
#print axioms Fixed50.PhysicalUnion.paidFresh
#print axioms Fixed50.PhysicalUnion.fresh
#print axioms Fixed50.PhysicalUnion.init
#print axioms Fixed50.PhysicalUnion.agree
end Fixed50.PhysicalUnion
