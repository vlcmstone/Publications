import F50Whole

/- Generated with via_laws.py. Every new derivation has a local
   prerequisite, never a global instance. See F50Fulfilled for its
   application to the concrete table and the original conclusion. -/


-- F50Result
namespace Fixed50.Result
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Physical
open Relay.JointGraph (Both)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem tapeVia {n} (q : Fin n) (M : ROM.Machine n) (z : Word)
    {R : Word → Prop} (d : ∀ w, LogProof.Result (M false) (Contract.input q z) w ↔ R w) :
    Both (atInput q M z) R :=
  tapeOfLaws lawForGrid q M z d

end

end Fixed50.Result

-- F50Field
namespace Fixed50.Recall
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Input (load)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word} {t : Tree}

theorem unpaddedVia (q : Fin n) (M : ROM.Machine n) (z : Word) :
    JointGraph.Both (BinaryShell.seed controller (Safety.body (channel (file q M) z)))
      (LogProof.Result (M false) (Contract.input q z)) := by
  have s := BinaryLift.lift (Refine.source q M [] z
    (Simulation.realization lawForGrid (file q M) z))
  refine ⟨s,fun y => ?_⟩
  obtain ⟨h,l,t,g⟩ := BinaryLift.functional s y
  obtain ⟨a,b,c⟩ := BinaryLift.first s y
  exact ⟨h,l,t,g,a,b,c,BinaryLift.eventual s y,BinaryLift.parallel s y⟩

theorem lastVia (h : Path (atInput q M z) t) :
    ∃ (ys : List Tree) (cap : Tree), Path (Orientation.bottom controller) cap ∧
      let u := load (data (channel (file q M) z)) cap
      ((List.length ys=2 ∧ args t []=ys++[BinaryShell.data u]) ∨
       (3≤List.length ys ∧ args t []=ys++[Boot.pad u])) := by
  obtain ⟨ys,b,e,k⟩ := Preserve.shape ((unpaddedVia (lawForGrid:=lawForGrid)) q M z) h
  obtain ⟨a,rfl,g⟩ := Preserve.loadPath (protectedData (channel (file q M) z)) e
  exact ⟨ys,a,g,k⟩

theorem recoverVia (h : Path (atInput q M z) t) : readRaw t = some (file q M,z) := by
  obtain ⟨ys,cap,d,e⟩ := (lastVia (lawForGrid:=lawForGrid)) h
  apply decoded d
  rcases e with ⟨l,a⟩|⟨l,a⟩
  · exact Extract.direct l a
  · exact Extract.padded l a

end Fixed50.Recall

-- F50View
namespace Fixed50.View
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Free Physical
open Relay.Look (Label)
open Relay.Early (Patch localRead)
open Recall (readRaw recover)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}
  {x y t : Tree} {d : Option (Label n)} {s : Word}

theorem dimensionVia (h : Path (atInput q M z) x) :
    (readRaw x).map (fun p => Numbering.records p.1 / 4) = some n := by
  rw [(Fixed50.Recall.recoverVia (lawForGrid:=lawForGrid)) h,Option.map_some]
  dsimp only
  rw [Numbering.size]
  congr 1
  omega

theorem knowsVia (h : Path (atInput q M z) x) (s : Word) :
    V n x s = Look.walk (ROM.zero q) s (Contract.input (ROM.zero q) z) x := by
  rw [V,dite_eq_left (show 0<n from (ROM.zero q).isLt),(Fixed50.Recall.recoverVia (lawForGrid:=lawForGrid)) h]
  rfl

theorem rootVia (h : Path (atInput q M z) x) :
    V n x [] = some (Contract.input (ROM.zero q) z,none) := by
  rw [(knowsVia (lawForGrid:=lawForGrid)) h]; rfl

theorem headerVia (h : Path (atInput q M z) x) (k : Nat) (s : Word) :
    poll n k x s=localRead (ROM.zero q) k x (Contract.input (ROM.zero q) z) s := by
  rw [poll,dite_eq_left (show 0<n from (ROM.zero q).isLt),(Fixed50.Recall.recoverVia (lawForGrid:=lawForGrid)) h]
  rfl

theorem computedVia (h : Path (atInput q M z) x) (f : Patch x y) (s : Word) :
    (∃ k, poll n k x s=some d) ↔ V n y s=d := by
  simp only [(headerVia (lawForGrid:=lawForGrid)) h,(knowsVia (lawForGrid:=lawForGrid)) (h.trans f.path)]
  exact f.exact

theorem equalVia (h : Path (atInput q M z) x) (f : Patch x y) : W n x=V n y := by
  funext s
  have t : ∃ d, ∃ k, poll n k x s=some d := ⟨_,((computedVia (lawForGrid:=lawForGrid)) h f s).mpr rfl⟩
  rw [W,dite_eq_left t]
  exact (((computedVia (lawForGrid:=lawForGrid)) h f s).mp t.choose_spec).symm

theorem totalVia (h : Path (atInput q M z) x) (f : Patch x y) :
    (∃ k, ∀ m ≥ k, ∀ s, poll n m x s=some (W n x s)) ∧
    ∀ s d, (∃ k, poll n k x s=some d) ↔ W n x s=d := by
  obtain ⟨k,g⟩ := f.adequate (ROM.zero q)
  rw [(equalVia (lawForGrid:=lawForGrid)) h f]
  refine ⟨⟨k,?_⟩,fun s _ => (computedVia (lawForGrid:=lawForGrid)) h f s⟩
  intro m r s
  rw [(headerVia (lawForGrid:=lawForGrid)) h,(knowsVia (lawForGrid:=lawForGrid)) (h.trans f.path)]
  exact g m r _ _

theorem materialVia (h : Path (atInput q M z) x) (f : Patch x y) :
    Path x y ∧ W n x=V n y ∧ W n y=W n x :=
  ⟨f.path,(equalVia (lawForGrid:=lawForGrid)) h f,((equalVia (lawForGrid:=lawForGrid)) (h.trans f.path) f.settled).trans ((equalVia (lawForGrid:=lawForGrid)) h f).symm⟩

theorem monotoneVia (h : Path (atInput q M z) x) (g : Path x t)
    {u} (f : Patch x y) (k : Patch t u)
    (v : ∀ a b, Path (atInput q M z) a → Path a b → Includes (V n a) (V n b)) :
    Includes (W n x) (W n t) := by
  rw [(equalVia (lawForGrid:=lawForGrid)) h f,(equalVia (lawForGrid:=lawForGrid)) (h.trans g) k]
  exact v _ _ (h.trans f.path) (f.monotone k g)

end Fixed50.View

-- F50Sites
namespace Fixed50.Sites
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Free Physical
open Relay.Early (Seek Mount Good Patch)
open Relay.Look (arms scan)
open Fixed50.Backwards (Kept)
open Growth (leaves)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {B x y a b t : Tree} {r : List Tree}
  {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}

theorem canonicalVia (law : Local (atInput q M z)) (h : Path (atInput q M z) x) :
    ∃ y, Patch x y ∧ Path x y ∧ View.W n x=View.V n y ∧
      View.W n y=View.W n x ∧
      (∀ t, Patch x t → t=y) ∧
      (∃ k, ∀ m ≥ k, ∀ s, View.poll n m x s=some (View.W n x s)) := by
  obtain ⟨y,f,j⟩ := materialize (w:=channel (file q M) z) law h
  exact ⟨y,f,f.path,(View.equalVia (lawForGrid:=lawForGrid)) h f,((View.materialVia (lawForGrid:=lawForGrid)) h f).2.2,j,((View.totalVia (lawForGrid:=lawForGrid)) h f).1⟩

theorem increaseVia (law : Local (atInput q M z)) (h : Path (atInput q M z) x)
    (e : Path x y)
    (mon : ∀ a b, Path (atInput q M z) a → Path a b → View.Includes (View.V n a) (View.V n b)) :
    View.Includes (View.W n x) (View.W n y) := by
  obtain ⟨_,p,_⟩ := (canonicalVia (lawForGrid:=lawForGrid)) law h
  obtain ⟨_,r,_⟩ := (canonicalVia (lawForGrid:=lawForGrid)) law (h.trans e)
  exact (View.monotoneVia (lawForGrid:=lawForGrid)) h e p r mon

end Fixed50.Sites

-- F50Direct
namespace Fixed50.Journal
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Look (arms spot Label walk)
open Relay.Canopy (packet)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {data : Word}
  {c : Tape.Cfg n} {ids : List Nat} {x y z a b : Tree}
  {N : Nodes n} {j : Fin n} {r d : Bool} {e : Look.Entry n}
  {s : Word} {label : Label n}

theorem directVia (law : Renamed N p M data)
    (h : Path (atInput p M data) x) (g : Path x y) (a : View.V n x s=some label) :
    View.target p M data s=some label ∧ View.V n y s=some label := by
  rw [(View.knowsVia (lawForGrid:=lawForGrid)) h] at a
  rw [(View.knowsVia (lawForGrid:=lawForGrid)) (h.trans g),View.target,← Numbering.atRoot]
  rw [View.normalized] at h
  exact whole law h g a

theorem retainedVia (law : Renamed N p M data) (h : Path (atInput p M data) x)
    (g : Path x y) : View.Includes (View.V n x) (View.V n y) :=
  fun _ _ f => ((directVia (lawForGrid:=lawForGrid)) law h g f).2

theorem promotedVia (law : Renamed N p M data)
    (h : Path (atInput p M data) x) (g : Path x y) (a : View.W n x s=some label) :
    View.target p M data s=some label ∧ View.W n y s=some label := by
  have v := unname law
  obtain ⟨t,f,_,eq,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) v h
  have inc := (Sites.increaseVia (lawForGrid:=lawForGrid)) v h g (fun _ _ d k => (retainedVia (lawForGrid:=lawForGrid)) law d k)
  refine ⟨?_,inc _ _ a⟩
  rw [eq] at a
  exact ((directVia (lawForGrid:=lawForGrid)) law (h.trans f.path) (.nil _) a).1

theorem containsVia (law : Renamed N p M data) (h : Path (atInput p M data) x) :
    View.Includes (View.V n x) (View.W n x) := by
  obtain ⟨_,f,_,eq,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) (unname law) h
  rw [eq]
  exact (retainedVia (lawForGrid:=lawForGrid)) law h f.path

end Fixed50.Journal

-- F50Cofinal
namespace Fixed50.Journal
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Look (arms scan spot Label walk)
open Relay.Service (duo)
open Fixed50.Deadline (Plan tour)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {data : Word}
  {c : Tape.Cfg n} {ids : List Nat} {x y z a b : Tree}
  {N : Nodes n} {s : Word} {label : Label n}

theorem realizedVia (law : Renamed N p M data) (e : View.target p M data s=some label) :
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
  rw [(View.knowsVia (lawForGrid:=lawForGrid)) f.path,Screen.walkExtra (w:=w) (same _)]
  exact t

theorem destinationVia (law : Renamed N p M data) (s : Word) :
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
      | some v => have a := ((directVia (lawForGrid:=lawForGrid)) law f (.nil _) e).1;rw [t] at a;contradiction
    · cases e : View.W n z s with
      | none => rfl
      | some v => have a := ((promotedVia (lawForGrid:=lawForGrid)) law f (.nil _) e).1;rw [t] at a;contradiction
  | some v =>
    obtain ⟨a,u,e⟩ := (realizedVia (lawForGrid:=lawForGrid)) law t
    refine ⟨a,u,?_⟩
    intro z f
    have read := ((directVia (lawForGrid:=lawForGrid)) law u.path f e).2
    exact ⟨read.trans t.symm,((containsVia (lawForGrid:=lawForGrid)) law (u.path.trans f) s v read).trans t.symm⟩

theorem extendVia (law : Renamed N p M data) (h : Path (atInput p M data) x) (s : Word) :
    ∃ y, Path x y ∧ ∀ z, Path y z → Agree p M data z s := by
  obtain ⟨a,u,e⟩ := (destinationVia (lawForGrid:=lawForGrid)) law s
  obtain ⟨b,j,q⟩ := Diamond.confluence h u.path
  exact ⟨b,j,fun _ f => e _ (q.trans f)⟩

theorem togetherVia (law : Renamed N p M data) (k : Nat) (addr : Word → Word)
    (h : Path (atInput p M data) x) :
    ∃ y, Path x y ∧ ∀ z, Path y z → ∀ s : Word, s.length≤k → Agree p M data z (addr s) := by
  induction k generalizing addr x with
  | zero =>
    obtain ⟨_,d,t⟩ := (extendVia (lawForGrid:=lawForGrid)) law h (addr [])
    refine ⟨_,d,?_⟩
    intro z f s e
    cases s with
    | nil => exact t z f
    | cons => simp at e
  | succ k ih =>
    obtain ⟨_,d,t⟩ := (extendVia (lawForGrid:=lawForGrid)) law h (addr [])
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

end Fixed50.Journal

-- F50VisitsTree
namespace Fixed50.Screen
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical
open Relay.Service (add child duo)
open Relay.Canopy (packet before opened scanStep)
open Relay.Cycle (config)
open Relay.ROM (rename little)
open Relay.Early (Tour)
open Relay.Fresh (Level atLevel)
open Relay.Occurrence (Door)
open Fixed50.Journal (Arm Done)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {z : Word} {ids : List Nat} {x y : Level} {i : Bool}

theorem instanceOfVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Journal.Laws (node p M) p M z := by
  constructor
  · obtain ⟨x,q,t⟩ := atStart lawForGrid p M z
    exact ⟨_,q,x,⟨_,Cycle.init p M [] z,t⟩,rfl⟩
  · intro c ids t g
    obtain ⟨x,w,rfl⟩ := g
    obtain ⟨u,r,b,h,k,f⟩ := focus lawForGrid w
    obtain ⟨_,_,_,_,_,_,o,l,e,_⟩ := h
    exact ⟨e,u,r.2,b.tour.join k,o,l,fun i => forget (f i)⟩

theorem renamedVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Journal.Renamed (labels p M) p M z :=
  (instanceOfVia (lawForGrid:=lawForGrid)) _ _ _

theorem localLawVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Sites.Local (atInput p M z) := Journal.unname ((renamedVia (lawForGrid:=lawForGrid)) p M z)

theorem activeVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Fibre.Live (atInput p M z) := by
  have law := (instanceOfVia (lawForGrid:=lawForGrid)) p M z
  obtain ⟨_,f,t⟩ := law.start
  have d := (Journal.active law t).up f.old.path
  let w := channel (file p M) z
  exact (d.extra (extra w)).up (shell w).1.1

end Fixed50.Screen

-- F50Queries
namespace Fixed50.Queries
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Sites (At)
open Relay.Early (Seek Patch)
open Relay.Look (arms scan walk spot)
open Relay.Question (DFA found root)
open Relay.Cache (supply result)
open Relay.Radius (reader inspect)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n m : Nat} {B x y : Tree} {p q : Fin n} {M : ROM.Machine n} {z : Word}

theorem exactWVia (Q : DFA n m) (g : 0<n)
    (law : Sites.Local (atInput q M z)) (d : Locations (atInput q M z))
    (h : Path (atInput q M z) x) :
    (accepts Q g x=true ↔ found Q Q.start (View.W n x)) ∧
    (∀ s, View.W n x s=reader (ROM.zero q) s (Contract.input (ROM.zero q) z) (inspect x)) := by
  obtain ⟨y,f,_,eq,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) law h
  obtain ⟨j,_,r⟩ := both (ROM.zero q) Q d f (.start h)
  have e : View.W n x = fun s => reader (ROM.zero q) s (Contract.input (ROM.zero q) z) (inspect x) := by
    funext s
    rw [eq,(View.knowsVia (lawForGrid:=lawForGrid)) (h.trans f.path)]
    exact (r _ _).symm
  rw [e]
  exact ⟨Question.rootRead j.1 rfl,fun _ => rfl⟩

end Fixed50.Queries

-- F50Window
namespace Fixed50.Window
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Sites (At Local)
open Backwards (Kept)
open Relay.Early (Seek Mount)
open Relay.Fibre (Live)
open Contract (chain)
open Relay.Look (arms scan)
open Relay.Question (DFA found)
open Relay.Occurrence (Surprise Region)
open Relay.Tagged (Restart)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n m : Nat} {B x y a b : Tree} {q : Fin n} {M : ROM.Machine n}
  {w z : Word} {r : List Tree}

theorem queryVia (Q : DFA n m) (g : 0<n)
    (law : Local (atInput q M z)) (bound : Bound (atInput q M z))
    (h : Path (atInput q M z) x) :
    Column.Recognized (Queries.accepts Q g) ∧
    (Queries.accepts Q g x=true ↔ found Q Q.start (View.W n x)) ∧
    (∀ s, View.W n x s=Radius.reader (ROM.zero q) s (Contract.input (ROM.zero q) z)
      (Radius.inspect x)) :=
  ⟨Queries.recognized Q g,(Queries.exactWVia (lawForGrid:=lawForGrid)) Q g law
    (resolve (w:=channel (file q M) z) law bound) h⟩

end Fixed50.Window

-- F50Tracked
namespace Fixed50.Screen
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Level atLevel)
open Relay.Occurrence (Region Stage Door)
open Relay.Question (DFA found)
open Relay.Early (Seek)
open Relay.Look (arms scan)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n m : Nat} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u : Tree} {i : Bool} {t : Level}

theorem pointVia (h : Point p M c ids t) : Stage (Side p M) t := by
  obtain ⟨_,_,trip,d,_,k⟩ := focus lawForGrid h
  exact (atDoor d k).before trip.trip

theorem alongVia (g : Next p M c i (Gate.arm i u,[])) : Region (Side p M) (Gate.arm i u) := by
  unfold Next at g
  split at g
  · obtain ⟨_,e,t⟩ := g
    refine ⟨Journal.productive i u,?_,?_⟩
    · intro a s f _ k
      obtain ⟨_,r,j⟩ := k.2.2
      exact (Occurrence.noPair e.trip (Journal.done t) (f.trans r) j).elim
    · intro y f a b d
      exact (Occurrence.noPair e.trip (Journal.done t) f ⟨a,b,d⟩).elim
  · obtain ⟨_,e,t⟩ := g
    exact (((pointVia (lawForGrid:=lawForGrid)) t).before e.trip).region

theorem fromSideVia (h : Side p M x) : Region (Side p M) x := by
  obtain ⟨_,_,_,g,q⟩ := h
  exact ((alongVia (lawForGrid:=lawForGrid)) g).down q

theorem initialRegionVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Region (Side p M) (atInput p M z) := by
  obtain ⟨_,_,cut,ten,g⟩ := beginAt (file p M) z
  have clear : 8∉[]++keep (preamble (file p M)) := by rw [filtered]; simp
  obtain ⟨x,h,r⟩ := logPath lawForGrid (preambleSteps (launch p M z)) g clear
  rw [filtered] at h r
  have d : Point p M (Contract.input p z) [50] x := ⟨_,Cycle.init p M [] z,r⟩
  exact paidBoot (((pointVia (lawForGrid:=lawForGrid)) d).before h.trip) cut ten

theorem siteRegionVia (h : Sites.At (atInput p M z) x) : Region (Side p M) x := by
  induction h with
  | start f => exact ((initialRegionVia (lawForGrid:=lawForGrid)) _ _ _).down f
  | arm e s j bit ih =>
    obtain ⟨d,k⟩ := ih.branches _ s.path _ _ j
    cases bit
    · exact (fromSideVia (lawForGrid:=lawForGrid)) d
    · exact (fromSideVia (lawForGrid:=lawForGrid)) k

theorem boundVia (p : Fin n) (M : ROM.Machine n) (z : Word) : Window.Bound (atInput p M z) := by
  intro x h
  exact ((siteRegionVia (lawForGrid:=lawForGrid)) h).descent

theorem local_head_budgetVia (h : Sites.At (atInput p M z) x)
    (s : Seek x y) (j : arms (Relay.Look.scan y).2=some (a,b)) :
    Early.search (19*Physical.height x) x=some y :=
  Window.budget (w:=channel (file p M) z) ((localLawVia (lawForGrid:=lawForGrid)) p M z) ((boundVia (lawForGrid:=lawForGrid)) p M z) h s j

theorem regularVia (Q : DFA n m) (g : 0<n) (h : Path (atInput p M z) x) :
    Column.Recognized (Queries.accepts Q g) ∧
    (Queries.accepts Q g x=true ↔ found Q Q.start (View.W n x)) ∧
    (∀ s, View.W n x s=Radius.reader (ROM.zero p) s (Contract.input (ROM.zero p) z)
      (Radius.inspect x)) :=
  (Window.queryVia (lawForGrid:=lawForGrid)) Q g ((localLawVia (lawForGrid:=lawForGrid)) p M z) ((boundVia (lawForGrid:=lawForGrid)) p M z) h

end Fixed50.Screen

-- F50Guide
namespace Fixed50.FrontierProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}

theorem laterVia (g : Next p M c i (x,[])) (h : Rim x y) : Later y := by
  have j : Develop (x,[]) y := ⟨y,[],rfl,h,.nil⟩
  unfold Next at g
  split at g
  · obtain ⟨_,f,k⟩ := g
    obtain ⟨z,e,q⟩ := f.trip.copy _ j
    have d := Fibre.finish (Journal.done k) q.path
    exact ⟨z,e,fun a => a.2 d.2.1,by rw [d.1];rfl⟩
  · obtain ⟨_,f,k⟩ := g
    obtain ⟨_,_,m,t,_⟩ := focus lawForGrid k
    obtain ⟨z,e,q⟩ := (f.join m).trip.copy _ j
    have dr := t.closed q
    exact ⟨z,e,fun a => dr.1 a.1,dr.2⟩

theorem doorVia (e : Door ids d (fun i => Gate.arm i u))
    (h : ∀ i, Next p M c i (Gate.arm i u,[])) :
    Guide p M c (atLevel d) := by
  intro x f _
  have j := Journal.productive false u
  rcases e.shape f with a|a
  · obtain ⟨b,w,r,k,m,i,z,y,v⟩ := e.expose a j
    exact .inr ⟨(e.read a).2.2,_,b,w,r,k,m,
      ⟨⟨u,h false,i.path⟩,SignalPath.noneYet y,(laterVia (lawForGrid:=lawForGrid)) (h false) i⟩,
      ⟨⟨u,h true,z.path⟩,SignalPath.noneYet v,(laterVia (lawForGrid:=lawForGrid)) (h true) z⟩⟩
  · obtain ⟨_,_,_,m,i,j,_⟩ := (e.full j).down a
    exact .inl ⟨_,_,_,m,⟨u,h false,i⟩,⟨u,h true,j⟩⟩

theorem guideVia (h : Point p M c ids d) : Guide p M c (atLevel d) := by
  obtain ⟨k,t,e,f,_,g⟩ := focus lawForGrid h
  have r : Door ids t (fun i => Gate.arm i k) := f
  exact ((doorVia (lawForGrid:=lawForGrid)) r g).before e.trip.strict

theorem Wing.readyVia (h : Wing p M c i x) (e : Path x y)
    (a : ¬ Clear y) : ∃ k, spot p c y=some k := by
  obtain ⟨_,h,j⟩ := h
  unfold Next at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    exact ⟨_,Fibre.stopped (Journal.done g) (f.trip.strict y (j.trans e) a)⟩
  · obtain ⟨t,f,g⟩ := h
    have d := (Journal.inspect ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) ⟨t,g,rfl⟩
      (f.trip.strict y (j.trans e) a)).1
    exact ⟨_,SignalPath.edit d⟩

theorem Wing.editVia (h : Wing p M c i x) (q : spot p c x=some (.inr c')) :
    Guide p M c' x ∧ ∀ z, Path x z → spot p c z=some (.inr c') := by
  obtain ⟨a,h,j⟩ := h
  unfold Next at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    cases (SignalPath.terminal f.trip.tour (Journal.done g) j q).1
  · obtain ⟨r,f,g⟩ := h
    obtain ⟨e,_,w⟩ := Journal.running ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) f.trip.tour ⟨r,g,rfl⟩ j q
    cases e
    exact ⟨(((guideVia (lawForGrid:=lawForGrid)) g).before f.trip.strict).down j,w⟩

theorem Wing.stableVia {v : Look.Entry n} (h : Wing p M c i x) (q : spot p c x=some v) :
    ∀ z, Path x z → spot p c z=some v := by
  obtain ⟨a,h,j⟩ := h
  unfold Next at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    obtain ⟨rfl,w⟩ := SignalPath.terminal f.trip.tour (Journal.done g) j q
    exact w
  · obtain ⟨r,f,g⟩ := h
    obtain ⟨rfl,_,w⟩ := Journal.running ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) f.trip.tour ⟨r,g,rfl⟩ j q
    exact w
variable {w : Word}

theorem rootVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Guide p M (Contract.input p z) (atInput p M z) := by
  obtain ⟨_,_,cut,ten,g⟩ := Screen.beginAt (file p M) z
  have clear : 8∉[]++keep (preamble (file p M)) := by rw [filtered]; simp
  obtain ⟨t,h,r⟩ := Screen.logPath lawForGrid (Screen.preambleSteps (launch p M z)) g clear
  rw [filtered] at h r
  have d : Point p M (Contract.input p z) [50] t := ⟨_,Cycle.init p M [] z,r⟩
  have k := (((guideVia (lawForGrid:=lawForGrid)) d).before h.trip.strict).before cut
  have live := (((Screen.pointVia (lawForGrid:=lawForGrid)) d).before h.trip).region.live.up (Free.path ten)
  exact (k.pad (w:=channel (file p M) z) live).before (Screen.beforeBoot _)

end Fixed50.FrontierProof

-- F50Prime
namespace Fixed50.FrontierProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Relay.Fresh (form blocked side atSide atZero)

theorem Fixed.partsVia (q : Promise (Children p M) x) (m : Mount x a b r) :
    Promise (Children p M) a ∧ Promise (Children p M) b := by
  obtain ⟨_,_,g,j⟩ := q.2 _ (.nil _) _ _ m.read
  exact ⟨Journal.next ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) g,Journal.next ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) j⟩

theorem arrangeVia (h : Guide p M c x) (q : Fixed p M x) :
    ∃ y a b r, Path x y ∧ (∀ s, walk p s c x=walk p s c y) ∧ Pair p M c y a b r := by
  rcases form q.2 with ⟨y,f,k⟩|⟨a,b,r,m,i,j⟩
  · rcases h _ f.path f.last with ⟨_,_,_,m,_⟩|⟨_,z,a,b,r,e,m,d,t⟩
    · rw [m.read] at k;contradiction
    have w := f.path.trans (.more (headStep e) (.nil _))
    have s := q.1.down w
    obtain ⟨l,r'⟩ := (Fixed.partsVia (lawForGrid:=lawForGrid)) s m
    refine ⟨z,a,b,r,w,?_,m,s,d.1,t.1,⟨l,d.2.2.still l⟩,⟨r',t.2.2.still r'⟩⟩
    intro u
    cases u with
    | nil => rfl
    | cons bit l =>
      cases bit <;> simp [walk,blocked f k,m.read,d.2.1,t.2.1]
  · rcases h _ (.nil _) (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩))) with
      ⟨_,_,_,k,d,t⟩|⟨w,_⟩
    · cases k.read.symm.trans m.read
      obtain ⟨l,r'⟩ := (Fixed.partsVia (lawForGrid:=lawForGrid)) q.1 m
      exact ⟨_,_,_,_,.nil _,fun _ => rfl,m,q.1,d,t,⟨l,i⟩,⟨r',j⟩⟩
    · rw [m.read] at w;contradiction

theorem Wing.closedVia (g : Wing p M c i x) (q : Fixed p M x) (off : spot p c x=none) :
    ∃ t, Seek x t ∧ arms (Relay.Look.scan t).2=none ∧ ∃ e, spot p c t=some e := by
  rcases form q.2 with ⟨y,f,k⟩|⟨_,_,_,m,_⟩
  · exact ⟨y,f,k,g.readyVia (lawForGrid:=lawForGrid) f.path f.last⟩
  · obtain ⟨_,a⟩ := g.readyVia (lawForGrid:=lawForGrid) (.nil _) (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩)))
    rw [off] at a
    contradiction

theorem Wing.primeVia (g : Wing p M c i x) (q : Fixed p M x) (off : spot p c x=none) :
    ∃ a b v, Path x a ∧ H a=some b ∧ (¬Path b a) ∧
      Fixed p M a ∧ Fixed p M b ∧ spot p c a=none ∧ spot p c b=some v ∧
      arms (Relay.Look.scan b).2=none := by
  obtain ⟨_,f,h,_,j⟩ := g.closedVia (lawForGrid:=lawForGrid) q off
  obtain ⟨a,b,v,k,r,s,t,d,w⟩ := predecessor f j off
  have u := k.trans (.more (headStep r) (.nil _))
  refine ⟨a,b,v,k,r,?_,⟨q.1.down k,.still s h⟩,⟨q.1.down u,.still t h⟩,
    d,w,Early.idle t h⟩
  intro l
  have e := (g.down u).stableVia (lawForGrid:=lawForGrid) w _ l
  rw [d] at e
  contradiction

theorem fixedStartVia (p : Fin n) (M : ROM.Machine n) (w : Word) (h : Path (atInput p M w) x)
    (f : Patch x x) : Fixed p M x :=
  ⟨Journal.site ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M w) (.start h),f⟩

end Fixed50.FrontierProof

-- F50Prepare
namespace Fixed50.FrontierProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Relay.Fresh (side atSide atZero)
open Fixed50.Cube (Layout Mask)
variable {d0 e : Request} {read test : Tree → MapAt n}

theorem oneVia (k : Nat) (g : Wing p M c i x) (q : Fixed p M x) (h : spot p c x=none) :
    Prepared (.mark k) x (side p c) := by
  obtain ⟨a,b,v,f,j,u,r,t,off,on,no⟩ := g.primeVia (lawForGrid:=lawForGrid) q h
  refine ⟨fun m => if m k then b else a,.wait f (.last k (headStep j) u),?_⟩
  intro m
  cases e : m k with
  | false =>
    simp only [e,Bool.false_eq_true,ite_false]
    refine ⟨r.2,?_⟩
    intro w
    cases w <;> simp [key,side,h,off,e]
  | true =>
    simp only [e,ite_true]
    refine ⟨t.2,?_⟩
    intro w
    cases v <;> cases w <;> simp [key,side,h,on,terminal,walk,no,e]

theorem parentsVia (l : Branch d0 p M) (k : Branch e p M) : Parent (.fork d0 e) p M := by
  intro c x h q fit
  obtain ⟨y,a,b,r,t,u,j⟩ := (arrangeVia (lawForGrid:=lawForGrid)) h q
  have eq : direct p c x=direct p c y := funext u
  rw [eq,Fit] at fit
  obtain ⟨_,l',r'⟩ := fit
  have a' : (fun s => direct p c y (false::s))=side p c a := by
    funext s
    exact atSide j.1 false s
  have b' : (fun s => direct p c y (true::s))=side p c b := by
    funext s
    exact atSide j.1 true s
  rw [a'] at l'
  rw [b'] at r'
  obtain ⟨m,g,a0,b0,a1,b1⟩ := j
  exact (combine ⟨m,g,a0,b0,a1,b1⟩
    (l a0 a1 l') (k b0 b1 r')).before t eq

theorem branchesVia (g : Parent (.fork d0 e) p M) : Branch (.fork d0 e) p M := by
  intro c x i h q f
  have root := f
  rw [Fit] at root
  obtain ⟨⟨b,t⟩,_⟩ := root
  cases w : spot p c x with
  | none => simp [side,w] at t
  | some z =>
    cases z with
    | inl o => simp [side,w,terminal] at t
    | inr d =>
      obtain ⟨r,u⟩ := h.editVia (lawForGrid:=lawForGrid) w
      have eq (a : Tree) (k : Path x a) : direct p d a=side p c a := by
        funext s
        simp only [direct,side,u _ k]
      rw [← eq x (.nil _)] at f
      exact (g r q f).readAs eq

theorem prepareVia (d : Request) (p : Fin n) (M : ROM.Machine n) :
    Parent d p M ∧ Branch d p M := by
  induction d with
  | skip =>
    constructor
    · intro _ _ _ q _
      exact retain q.2 _
    · intro _ _ _ _ q _
      exact retain q.2 _
  | mark k =>
    constructor
    · intro c x _ _ h
      simp [Fit,direct,walk] at h
    · intro _ _ _ g q h
      exact (oneVia (lawForGrid:=lawForGrid)) k g q (atZero.mp h)
  | fork a b ih kh =>
    have r : Parent (.fork a b) p M := (parentsVia (lawForGrid:=lawForGrid)) ih.2 kh.2
    exact ⟨r,(branchesVia (lawForGrid:=lawForGrid)) r⟩

end Fixed50.FrontierProof

-- F50Hypercube
namespace Fixed50.FrontierProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Fixed50.Cube (Layout Mask idle Cost Incl gap publish)
open Fixed50.View (W V target)
variable {q : Fin n} {J : List Word} {d₀ : List Nat} {f : Mask → Tree}

theorem readAtVia (h : Path (atInput q M z) x) :
    V n x=direct (ROM.zero q) (Contract.input (ROM.zero q) z) x :=
  funext ((View.knowsVia (lawForGrid:=lawForGrid)) h)

theorem localCubeVia (h : Path (atInput q M z) x)
    (nodup : J.Nodup) (on : ∀ s ∈ J, Eligible (W n x) s) :
    ∃ d f, (names d).Perm (List.range J.length) ∧ (∀ t, key d t=index J t) ∧
      Layout (names d) x f ∧ ∀ m, Patch (f m) (f m) ∧
        Effect d m (W n x) (V n (f m)) := by
  obtain ⟨y,k,r,e,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) ((Screen.localLawVia (lawForGrid:=lawForGrid)) q M z) h
  have b := h.trans r
  let a := ROM.zero q
  let N := Numbering.normalized q M
  have v : W n x=direct a (Contract.input a z) y := e.trans ((readAtVia (lawForGrid:=lawForGrid)) b)
  rw [v] at on
  obtain ⟨d,rq,perm,keys⟩ := compile nodup (fun s g => admissible (on s g))
  have p : Path (atInput a N z) y := by rw [View.normalized] at b;exact b
  obtain ⟨f,l,u⟩ := ((prepareVia (lawForGrid:=lawForGrid)) d a N).1 (((rootVia (lawForGrid:=lawForGrid)) a N z).down p)
    ((fixedStartVia (lawForGrid:=lawForGrid)) a N z p k.settled) rq
  refine ⟨d,f,perm,keys,.wait r l,?_⟩
  intro m
  rw [v,(readAtVia (lawForGrid:=lawForGrid)) (b.trans (l.access m))]
  exact u m

theorem prepare_frontierVia (h : Path (atInput q M z) x)
    (nodup : J.Nodup) (on : ∀ s ∈ J, Eligible (W n x) s) :
    ∃ (d : List Nat) (f : Mask → Tree), d.Perm (List.range J.length) ∧ Layout d x f ∧ Answers q M z x J f := by
  obtain ⟨d,f,perm,keys,l,b⟩ := (localCubeVia (lawForGrid:=lawForGrid)) h nodup on
  refine ⟨names d,f,perm,l,?_⟩
  intro m
  have r := h.trans (l.access m)
  obtain ⟨a,t⟩ := b m
  refine ⟨a,(View.equalVia (lawForGrid:=lawForGrid)) r a,?_⟩
  intro s
  specialize t s
  rw [keys] at t
  unfold picked
  cases u : index J s with
  | none => rw [u] at t; exact t
  | some i =>
    rw [u] at t
    have d : W n x s=none ∧ (V n (f m) s).isSome=m i := t
    cases v : V n (f m) s with
    | none =>
      have k := d.2
      rw [v] at k
      simp [← k,d.1]
    | some y =>
      have k := d.2
      rw [v] at k
      have j := ((Journal.directVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) q M z) r (.nil _) v).1
      simp [← k,j]

theorem betweenVia (h : Path (atInput p M z) x) (g : Answers p M z x J f)
    (a : Path x y) (b : Path y (f idle)) : W n y=W n x := by
  have law := (Screen.renamedVia (lawForGrid:=lawForGrid)) p M z
  funext s
  cases u : W n x s with
  | some v => exact ((Journal.promotedVia (lawForGrid:=lawForGrid)) law h a u).2
  | none =>
    cases t : W n y s with
    | none => rfl
    | some v =>
      have d := ((Journal.promotedVia (lawForGrid:=lawForGrid)) law (h.trans a) b t).2
      rw [(silent g).1,u] at d
      contradiction

theorem hypercubeVia (h : Path (atInput q M z) x)
    (nodup : J.Nodup) (on : ∀ s ∈ J, Eligible (W n x) s) :
    ∃ (d : List Nat) (f : Mask → Tree) (vs : List Tree),
      d.Perm (List.range J.length) ∧ Layout d x f ∧ Answers q M z x J f ∧
      vs.length=2^J.length ∧ vs.Nodup ∧ (∀ y, y ∈ vs ↔ ∃ m, f m=y) ∧
      (∀ y ∈ vs, Path x y) ∧
      (∀ y, Path x y → Path y (f idle) → W n y=W n x) ∧
      (∀ a b, Path (f a) (f b) ↔ Incl d a b) ∧
      (∀ a b, Incl d a b → Cost (gap d a b) (f a) (f b) ∧
        ∀ k, Cost k (f a) (f b) → gap d a b ≤ k) ∧
      (∀ (a : Mask) (t : List Nat), t.Nodup → (∀ i ∈ t, i ∈ d ∧ a i=false) →
        Cost t.length (f a) (f (publish t a))) := by
  obtain ⟨d,f,r,l,e⟩ := prepare_frontierVia (lawForGrid:=lawForGrid) h nodup on
  have no := r.symm.nodup List.nodup_range
  obtain ⟨vs,nv,k,a,b⟩ := Cube.vertices l no
  rw [r.length_eq,List.length_range] at nv
  exact ⟨d,f,vs,r,l,e,nv,k,a,b,fun _ => (betweenVia (lawForGrid:=lawForGrid)) h e,fun _ _ => l.order,
    fun _ _ i => Cube.cube_distance l i,fun _ t j u => Cube.permute l no t j u⟩

end Fixed50.FrontierProof

-- F50Ordered
namespace Fixed50.FrontierProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Relay.Focus (insert Schedule)
open Fixed50.Cube (idle write)
open Fixed50.View (W V target)
open LeftmostH (Step)
variable {q : Fin n} {J : List Word} {U : MapAt n}

theorem restingVia (h : Path (atInput p M z) x) : ∃ t, Pause n x t := by
  obtain ⟨_,f,k⟩ := prepare_frontierVia (lawForGrid:=lawForGrid) (J:=[]) h (by simp) (by simp)
  exact ⟨_,k.2.1.access idle,fun _ => (betweenVia (lawForGrid:=lawForGrid)) h k.2.2,(silent k.2.2).2⟩

theorem realVia (h : Path (atInput p M z) x) (q : W n x s=some (c,none)) (i : Bool) :
    target p M z (s++[i])=some (Report.action (Numbering.normalized p M) i c) := by
  have a := ((Journal.promotedVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) h (.nil _) q).1
  rw [target,← Numbering.atRoot] at a ⊢
  exact Report.child a i

theorem singletonVia (h : Path (atInput p M z) x) (q : W n x s=some (c,none))
    (off : W n x (s++[i])=none) :
    ∃ a b, Pause n x a ∧ Step a b ∧ W n a (s++[i])=none ∧
      W n b=insert (W n x) (s++[i]) (Report.action (Numbering.normalized p M) i c) ∧
      V n b=W n b := by
  have ok : ∀ t ∈ [s++[i]], Eligible (W n x) t := by
    intro t j
    rw [List.mem_singleton.mp j]
    exact ⟨s,i,c,rfl,q,off⟩
  obtain ⟨d,f,j,l,r⟩ := prepare_frontierVia (lawForGrid:=lawForGrid) h (by simp) ok
  have a := silent r
  let m := Cube.write 0 true idle
  have b : Step (f idle) (f m) :=
    Cube.edge l (j.symm.nodup List.nodup_range) (j.mem_iff.mpr (by simp)) rfl
  refine ⟨_,_,⟨l.access idle,fun _ => (betweenVia (lawForGrid:=lawForGrid)) h r,a.2⟩,b,by rw [a.1,off],?_,(r m).2.1.symm⟩
  funext t
  rw [(r m).2.1,(r m).2.2 t]
  by_cases u : t=s++[i]
  · subst t
    simp [Relay.Focus.insert,picked,index,m,Cube.write,(realVia (lawForGrid:=lawForGrid)) h q i]
  · simp [Relay.Focus.insert,picked,index,u]

theorem orderedVia (h : Path (atInput p M z) x)
    (q : Schedule (Numbering.normalized p M) (W n x) J U) :
    ∃ y, Ordered n x J y ∧ W n y=U ∧ V n y=U := by
  generalize e : W n x=T at q
  induction q generalizing x with
  | endAt =>
    obtain ⟨a,u⟩ := (restingVia (lawForGrid:=lawForGrid)) h
    exact ⟨_,.stop u,(u.2.1 a u.1 (.nil _)).trans e,u.2.2.trans e⟩
  | add d f _ ih =>
    rw [← e] at d f
    obtain ⟨a,b,g,k,j,w,t⟩ := (singletonVia (lawForGrid:=lawForGrid)) h d f
    have r := g.2.1 a g.1 (.nil _)
    have a' := w
    rw [← r] at a'
    rw [e] at w
    obtain ⟨_,u,y,z⟩ := ih (h.trans (g.1.trans (.more k (.nil _)))) w
    exact ⟨_,.next g k j a' t u,y,z⟩

end Fixed50.FrontierProof

-- F50Exact
namespace Fixed50.FrontierProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Relay.Focus (masked scheduleMask)
open Fixed50.View (W V target)
variable {P : Forest.Mask}

theorem finiteVia (h : Path (atInput p M z) x) : Forest.Request (domain n x) := by
  obtain ⟨y,_,r,e,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) ((Screen.localLawVia (lawForGrid:=lawForGrid)) p M z) h
  have b := h.trans r
  unfold domain
  rw [e]
  refine ⟨by change (V n y []).isSome=true; rw [(View.rootVia (lawForGrid:=lawForGrid)) b]; rfl,?_,Growth.leaves y,?_⟩
  · intro a t f
    obtain ⟨_,u⟩ := Option.isSome_iff_exists.mp f
    rw [(View.knowsVia (lawForGrid:=lawForGrid)) b] at u
    apply Option.isSome_iff_exists.mpr
    simp only [(View.knowsVia (lawForGrid:=lawForGrid)) b]
    exact SignalPath.ancestors u
  · intro s f
    obtain ⟨_,u⟩ := Option.isSome_iff_exists.mp f
    rw [(View.knowsVia (lawForGrid:=lawForGrid)) b] at u
    exact SignalPath.depth u

end Fixed50.FrontierProof

-- F50RouteProof
namespace Fixed50.PhysicalUnion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.FrontierProof (Wing)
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
open Fixed50.Screen (Next Point focus)
open Fixed50.FrontierProof (later mountExtra)
variable {w : Word}

theorem exposeVia (e : Door ids d (fun i => Gate.arm i u))
    (h : ∀ i, Next p M c i (Gate.arm i u,[]))
    (j : Develop d x) : Shut p M c x := by
  obtain ⟨f,g,a,e,i,j',o,k,n,silent⟩ := e
  obtain ⟨b,r,rfl,m,z⟩ := j
  rw [e] at m
  obtain ⟨f',g',a',rfl,s,t,v⟩ := m.three
  dsimp only at i j'
  have one : Rim (Gate.arm false u) (app f' a') := by rw [i];exact .keep s v
  have two : Rim (Gate.arm true u) (app g' a') := by rw [j'];exact .keep t v
  refine ⟨f',g',a',r,rfl,⟨rfl,(Journal.productive false u).down one.path,?_⟩,
    ⟨⟨u,h false,one.path⟩,SignalPath.noneYet (silent _ _ one),(Fixed50.FrontierProof.laterVia (lawForGrid:=lawForGrid)) (h false) one⟩,
    ⟨⟨u,h true,two.path⟩,SignalPath.noneYet (silent _ _ two),(Fixed50.FrontierProof.laterVia (lawForGrid:=lawForGrid)) (h true) two⟩⟩
  intro l t x y
  rw [Fibre.held n k o (Cone.compose z t),Fibre.held n k o z]

theorem routeDoorVia (e : Door ids d (fun i => Gate.arm i u))
    (h : ∀ i, Next p M c i (Gate.arm i u,[])) :
    Route p M c (atLevel d) := by
  intro x f _
  rcases e.shape f with a|a
  · exact .inr ((exposeVia (lawForGrid:=lawForGrid)) e h a)
  · obtain ⟨_,_,_,m,i,j,_⟩ := (e.full (Journal.productive false u)).down a
    exact .inl ⟨_,_,_,m,⟨u,h false,i⟩,⟨u,h true,j⟩⟩

theorem routeNodeVia (h : Point p M c ids d) : Route p M c (atLevel d) := by
  obtain ⟨k,t,e,f,_,g⟩ := focus lawForGrid h
  have r : Door ids t (fun i => Gate.arm i k) := f
  exact ((routeDoorVia (lawForGrid:=lawForGrid)) r g).before e.trip.strict

theorem routeRootVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Route p M (Contract.input p z) (atInput p M z) := by
  obtain ⟨_,_,cut,ten,g⟩ := Screen.beginAt (file p M) z
  have clear : 8∉[]++keep (preamble (file p M)) := by rw [filtered]; simp
  obtain ⟨t,h,r⟩ := Screen.logPath lawForGrid (Screen.preambleSteps (launch p M z)) g clear
  rw [filtered] at h r
  have d : Point p M (Contract.input p z) [50] t := ⟨_,Cycle.init p M [] z,r⟩
  have k := (((routeNodeVia (lawForGrid:=lawForGrid)) d).before h.trip.strict).before cut
  have live := (((Screen.pointVia (lawForGrid:=lawForGrid)) d).before h.trip).region.live.up (Free.path ten)
  exact (k.pad (w:=channel (file p M) z) live).before (Screen.beforeBoot _)

end Fixed50.PhysicalUnion

-- F50Positions
namespace Fixed50.PhysicalUnion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.FrontierProof (Wing direct MapAt)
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
open Fixed50.Screen (Next Point)
variable {v : Look.Entry n} {js : List Nat}

theorem columnVia (g : Wing p M c i a) (q : Col a b) : spot p c a=spot p c b := by
  obtain ⟨_,h,j⟩ := g
  unfold Next at h
  split at h
  · obtain ⟨_,w,f⟩ := h
    rcases absorb w.trip.tour j q with u|⟨_,l,r⟩
    · have a := Journal.done f
      rw [Fibre.stopped a u,Fibre.stopped a (u.trans (pathOf q))]
    · exact lock l r
  · obtain ⟨t,w,f⟩ := h
    rcases absorb w.trip.tour j q with u|⟨_,l,r⟩
    · have d := (Journal.inspect ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) ⟨t,f,rfl⟩ u).1
      have b := (Journal.inspect ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) ⟨t,f,rfl⟩ (u.trans (pathOf q))).1
      rw [SignalPath.edit d,SignalPath.edit b]
    · exact lock l r
variable {k : Place n}

theorem From.preserveVia (g : From p M k x) (q : Path x y) : Now p k x → Now p k y := by
  cases k with
  | start c => exact fun _ => ⟨_,rfl⟩
  | arm c i =>
    rw [available,available]
    rintro ⟨_,u⟩
    exact ⟨_,(Wing.stableVia (lawForGrid:=lawForGrid)) g u _ q⟩

theorem From.columnsVia (g : From p M k x) : Stable x (Now p k) := by
  intro y u a t
  have b : Path x y := by
    rcases u with rfl|e
    · exact .nil _
    · exact .more (headStep e) (.nil _)
  have f := g.down b
  cases k with
  | start c => exact iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩
  | arm c i =>
    rw [available,available,(columnVia (lawForGrid:=lawForGrid)) f t]

theorem From.arriveVia (g : From p M k x) (h : Seek x y) :
    Halted y ∨
      Aligned p M k y ∧ (SplitAt p M (k.state M) y ∨ Shut p M (k.state M) y) := by
  cases k with
  | start c => exact .inr ⟨fun _ _ => rfl,Route.down g h.path _ (.nil _) h.last⟩
  | arm c i =>
    obtain ⟨a,q,j⟩ := (show Wing p M c i x from g)
    unfold Next at q
    cases t : M i c.q c.a with
    | none =>
      rw [t] at q
      obtain ⟨_,w,m⟩ := q
      have u := w.trip.strict y (j.trans h.path) h.last
      left
      intro b r
      obtain ⟨l,d,_⟩ := Fibre.finish (Journal.done m) (u.trans r)
      refine ⟨fun f => f.2 d,?_⟩
      simp [Opened,l,arms]
    | some v =>
      obtain ⟨q',r,d⟩ := v
      rw [t] at q
      obtain ⟨b,w,m⟩ := q
      have u := w.trip.strict y (j.trans h.path) h.last
      have e : Place.state M (.arm c i)=Tape.move c q' r d := by simp [Place.state,t]
      right
      refine ⟨?_,?_⟩
      · intro t h
        have v := (Journal.inspect ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []) ⟨b,m,rfl⟩ (u.trans h)).1
        funext s
        rw [e,Place.read,side,SignalPath.edit v]
        rfl
      · rw [e]
        exact (routeNodeVia (lawForGrid:=lawForGrid)) m _ u h.last

theorem From.endsVia (g : From p M k x) (h : Seek x y) (q : Path y t) : ¬ Clear t := by
  rcases g.arriveVia (lawForGrid:=lawForGrid) h with u|⟨_,⟨_,_,_,m,_⟩|r⟩
  · exact (u _ q).1
  · exact Ready.stop (.inr (.inl (m.stays _ q)))
  · exact (r.descent q).1

theorem From.blockedVia (g : From p M k x) (h : Seek x y) (e : ¬ Opened y) :
    Stable y Opened ∧ (∀ a b, Path y a → Path a b → Opened a → Opened b) := by
  rcases g.arriveVia (lawForGrid:=lawForGrid) h with u|⟨_,⟨_,_,_,m,_⟩|r⟩
  · refine ⟨?_,fun a _ q _ v => ((u a q).2 v).elim⟩
    intro b d t f
    have q : Path y b := by
      rcases d with rfl|d
      · exact .nil _
      · exact .more (headStep d) (.nil _)
    exact iff_of_false (u _ (q.trans (pathOf f))).2 (u _ q).2
  · exact (e ⟨_,_,m.read⟩).elim
  · exact ⟨r.columns,fun _ _ f j a => (r.descent f).2 a _ j⟩

end Fixed50.PhysicalUnion

-- F50Seams
namespace Fixed50.PhysicalUnion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.FrontierProof (Children direct)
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
open Growth (leaves)
variable {k : Place n} {v : Tree}

theorem patchExistsVia (g : Promise (Children p M) x) (f : Kept x) : ∃ t, Patch x t := by
  suffices ∀ (m : Nat) (x : Tree), leaves x < m → Promise (Children p M) x →
      Kept x → ∃ t, Patch x t from this _ x (Nat.lt_succ_self _) g f
  intro m
  induction m with
  | zero => intro x t;omega
  | succ m ih =>
    intro x h g f
    obtain ⟨y,e⟩ := (g.1 x (.nil _)).1
    cases t : arms (Relay.Look.scan y).2 with
    | none => exact ⟨_,.still e t⟩
    | some z =>
      obtain ⟨a,b⟩ := z
      obtain ⟨r,j,u,v⟩ := g.2 _ e.path _ _ t
      obtain ⟨q,d⟩ := Sites.inside j (f.down e.path)
      obtain ⟨sa,sb⟩ := Backwards.shrink e f t
      have law := (Screen.instanceOfVia (lawForGrid:=lawForGrid)) p M []
      obtain ⟨_,l⟩ := ih a (by omega) (Journal.next law u) q
      obtain ⟨_,r⟩ := ih b (by omega) (Journal.next law v) d
      exact ⟨_,.split g.1 e j l r⟩

theorem exposedVia (v : Valid p M k x) (e : Seek x y) (t : arms (Relay.Look.scan y).2=some (a,b)) :
    Aligned p M k y ∧
    (∃ l, Mount y a b l) ∧ Valid p M (k.child M false) a ∧ Valid p M (k.child M true) b := by
  have o : Opened y := ⟨a,b,t⟩
  rcases v.source.arriveVia (lawForGrid:=lawForGrid) e with h|⟨d,⟨f,g,l,m,u,w⟩|r⟩
  · exact ((h _ (.nil _)).2 o).elim
  · cases m.read.symm.trans t
    obtain ⟨j,q⟩ := Sites.inside m (v.kept.down e.path)
    obtain ⟨sa,sb⟩ := (FrontierProof.Fixed.partsVia (lawForGrid:=lawForGrid)) (v.promise.down e.path) m
    exact ⟨d,⟨_,m⟩,⟨j,sa,u⟩,⟨q,sb,w⟩⟩
  · exact (r.unpaid o).elim

theorem pairedVia (g : Valid p M k x) (e : Seek x y) (j : arms (Relay.Look.scan y).2=some (a,b))
    (d : y=chain (app a b) l) (q : Path x t) (w : Path a u) (f : Path b v)
    (h : Rel l r) (s : Seek t (chain (app u v) r)) :
    Present p k t [] ∧
    (∀ z, Present p k t (false::z) ↔ Present p (k.child M false) u z) ∧
    (∀ z, Present p k t (true::z) ↔ Present p (k.child M true) v z) := by
  obtain ⟨tag,⟨i,m⟩,a',b'⟩ := (exposedVia (lawForGrid:=lawForGrid)) g e j
  have h' := sameSuffix m d
  subst i
  obtain ⟨u',t'⟩ := adjust m w f h
  obtain ⟨_,l⟩ := (patchExistsVia (lawForGrid:=lawForGrid)) (a'.promise.down w) (a'.kept.down w)
  obtain ⟨_,r⟩ := (patchExistsVia (lawForGrid:=lawForGrid)) (b'.promise.down f) (b'.kept.down f)
  exact pairRead (g.promise.1.down q) s u' (fun _ z => tag _ (t'.trans z)) l r

end Fixed50.PhysicalUnion

-- F50Concrete
namespace Fixed50.PhysicalUnion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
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

theorem paidFreshVia (g : Valid p M k x) (h : Seek x y) (d : ¬ Opened y)
    (q : Path x t) (f : Seek t u) (j : Parallel y u) (o : Opened u) :
    Present p k t [] ∧ ∀ b s, ¬ Present p k t (b::s) := by
  obtain ⟨v',d',m',ink,rfl⟩ := j
  have path := ink.path m'
  rcases g.source.arriveVia (lawForGrid:=lawForGrid) h with fin|⟨a,⟨_,_,_,b,_⟩|r⟩
  · exact ((fin _ path).2 o).elim
  · exact (d ⟨_,_,b.read⟩).elim
  · obtain ⟨u,v,l,m,u₀,v₀⟩ := r.paid ⟨v',d',m',ink,rfl⟩ o
    obtain ⟨p₀,p₁⟩ := (FrontierProof.Fixed.partsVia (lawForGrid:=lawForGrid)) (g.promise.down (q.trans f.path)) m
    have u' := u₀.2.2.still p₀
    have v' := v₀.2.2.still p₁
    have b := pairRead (g.promise.1.down q) f m
      (show Aligned p M k _ from fun _ z => a _ (path.trans z)) u' v'
    refine ⟨b.1,?_⟩
    intro bit s
    cases bit
    · exact fun present => blank p₀ u₀ s ((b.2.1 s).mp present)
    · exact fun present => blank p₁ v₀ s ((b.2.2 s).mp present)

theorem freshVia (g : Valid p M k x) (h : Seek x y) (d : ¬ Opened y)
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
    obtain ⟨r,l⟩ := (paidFreshVia (lawForGrid:=lawForGrid)) g h d q f j o
    exact ⟨iff_of_true r (.inr o),l⟩

def physicalVia (p : Fin n) (M : ROM.Machine n) : Cylinder (Place n) where
  valid := Valid p M
  read := Present p
  directAt := Now p
  next := Place.child M
  kept := fun g => g.kept
  search := fun g => g.promise.1
  finalAt := fun g h q => g.source.endsVia (lawForGrid:=lawForGrid) h q
  columns := fun g => g.source.columnsVia (lawForGrid:=lawForGrid)
  retain := fun g q v => (g.source.down q).preserveVia (lawForGrid:=lawForGrid) v
  gate := fun g s k => (g.source.blockedVia (lawForGrid:=lawForGrid) s k).1
  fixedGate := fun g s k q v => (g.source.blockedVia (lawForGrid:=lawForGrid) s k).2 _ _ q v
  fresh := fun g => (freshVia (lawForGrid:=lawForGrid)) g
  armsAt := fun g s j => ((exposedVia (lawForGrid:=lawForGrid)) g s j).2.2
  paired := fun g s j e q a b z f => (pairedVia (lawForGrid:=lawForGrid)) g s j e q a b z f

theorem initVia (h : Path (atInput p M z) x) :
    Valid (ROM.zero p) (Numbering.normalized p M) (first p z) x := by
  rw [View.normalized] at h
  exact ⟨Backwards.start _ h, Journal.site ((Screen.instanceOfVia (lawForGrid:=lawForGrid)) _ _ _) (.start h),
    ((routeRootVia (lawForGrid:=lawForGrid)) _ _ _).down h⟩

theorem agreeVia (h : Path (atInput p M z) x) (s : Word) :
    Present (ROM.zero p) (first p z) x s ↔ ∃ e, View.W n x s=some e := by
  obtain ⟨_,f,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) ((Screen.localLawVia (lawForGrid:=lawForGrid)) p M z) h
  rw [material f,(View.equalVia (lawForGrid:=lawForGrid)) h f,(View.knowsVia (lawForGrid:=lawForGrid)) (h.trans f.path)]
  rfl

end Fixed50.PhysicalUnion

-- F50Union
namespace Fixed50.PhysicalUnion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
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
open Fixed50.Residue (Unrestricted one)
open Fixed50.View (W)
open LeftmostH (Step)
variable {v : Mask → Tree} {d₀ : List Nat} {m : Mask} {e : Label n} {q : Word}

theorem primitiveVia (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup) :
    (∀ s m, Published n (v m) s ↔
      Published n x s ∨ ∃ i, m i=true ∧ Published n (v (one i)) s) ∧
    (∀ i a b, New n x (v (one i)) a → New n x (v (one i)) b → a=b) ∧
    (∀ m a b, New n x (v m) (a++b) → b≠[] → Published n x a) := by
  obtain ⟨u,w,g⟩ := Residue.cylinder_union
    ((physicalVia (lawForGrid:=lawForGrid)) (ROM.zero p) (Numbering.normalized p M)) ((initVia (lawForGrid:=lawForGrid)) h) j d
  have E (m : Mask) (s : Word) :
      Present (ROM.zero p) (first p z) (v m) s ↔ Published n (v m) s :=
    (agreeVia (lawForGrid:=lawForGrid)) (h.trans (j.path m)) s
  refine ⟨?_,?_,?_⟩
  · intro s m
    rw [← E m s]
    exact (u s m).trans (or_congr ((agreeVia (lawForGrid:=lawForGrid)) h s)
      (exists_congr (fun i => and_congr Iff.rfl (E (one i) s))))
  · rintro i a b ⟨f,r⟩ ⟨t,l⟩
    exact w i a b ((E _ _).mpr f) (fun k => r (((agreeVia (lawForGrid:=lawForGrid)) h a).mp k))
      ((E _ _).mpr t) (fun k => l (((agreeVia (lawForGrid:=lawForGrid)) h b).mp k))
  · rintro m a b ⟨f,r⟩ t
    exact ((agreeVia (lawForGrid:=lawForGrid)) h a).mp (g m a b ((E _ _).mpr f)
      (fun k => r (((agreeVia (lawForGrid:=lawForGrid)) h (a++b)).mp k)) t)

theorem identifyVia (h : Path (atInput p M z) x) (q : Path x y) (r : Path x t)
    (a : W n y s=some e) (b : Published n t s) : W n t s=some e := by
  obtain ⟨v,u⟩ := b
  have law := (Screen.renamedVia (lawForGrid:=lawForGrid)) p M z
  have i := ((Journal.promotedVia (lawForGrid:=lawForGrid)) law (h.trans q) (.nil _) a).1
  have j := ((Journal.promotedVia (lawForGrid:=lawForGrid)) law (h.trans r) (.nil _) u).1
  exact u.trans (j.symm.trans i)

theorem union_WVia (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup) (m : Mask) (s : Word) (e : Label n) :
    W n (v m) s=some e ↔ W n x s=some e ∨
      ∃ i ∈ d₀, m i=true ∧ W n (v (one i)) s=some e := by
  constructor
  · intro a
    rcases (((primitiveVia (lawForGrid:=lawForGrid)) h j d).1 s m).mp ⟨_,a⟩ with u|⟨i,k,b⟩
    · exact .inl ((identifyVia (lawForGrid:=lawForGrid)) h (j.path m) (.nil _) a u)
    have c := (identifyVia (lawForGrid:=lawForGrid)) h (j.path m) (j.path (one i)) a b
    by_cases w : i ∈ d₀
    · exact .inr ⟨i,w,k,c⟩
    · left
      have u : v (one i)=x := j.quiet (fun k f => by
        have ne : k≠i := fun u => w (u ▸ f)
        simp [Residue.one,ne])
      rw [u] at c
      exact c
  · rintro (a|⟨i,_,k,b⟩)
    · exact ((Journal.promotedVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) h (j.path m) a).2
    have r : Cube.Incl d₀ (one i) m := by
      intro t _ f
      have e : t=i := of_decide_eq_true f
      rw [e];exact k
    exact ((Journal.promotedVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z)
      (h.trans (j.path (one i))) (j.more r) b).2

theorem atomic_WVia (h : Path (atInput p M z) x)
    (f : Step x y) (a : New n x y s) (b : New n x y q) : s=q := by
  obtain ⟨_,j,rfl⟩ := singleton f 0
  exact ((primitiveVia (lawForGrid:=lawForGrid)) h j (by simp)).2.1 0 s q a b

end Fixed50.PhysicalUnion

-- F50Capacity
namespace Fixed50.PhysicalUnion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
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
open Fixed50.Residue (Unrestricted one)
open Fixed50.View (W)
variable {v : Mask → Tree} {d₀ : List Nat} {m : Mask} {q : Word} {N : Nat}

theorem prefixPresentVia (h : Path (atInput p M z) x)
    {a b : Word} (r : Published n x (a++b)) : Published n x a := by
  obtain ⟨y,_,f,g,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) ((Screen.localLawVia (lawForGrid:=lawForGrid)) p M z) h
  obtain ⟨e,j⟩ := r
  rw [g,(View.knowsVia (lawForGrid:=lawForGrid)) (h.trans f)] at j
  unfold Published
  simp only [g,(View.knowsVia (lawForGrid:=lawForGrid)) (h.trans f)]
  exact SignalPath.ancestors j

end Fixed50.PhysicalUnion

-- F50ProjectStep
namespace Fixed50.Projection
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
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

theorem remainsVia (h : Path (atInput p M z) x) (q : Path x y) (d : Published n x s) :
    Published n y s := by
  obtain ⟨a,u⟩ := d
  exact ⟨a,((Journal.promotedVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) h q u).2⟩

theorem equalAtVia (h : Path (atInput p M z) x) (q : Path x y) (g : ¬New n x y s) :
    W n y s=W n x s := by
  by_cases a : Published n x s
  · obtain ⟨e,j⟩ := a
    exact ((Journal.promotedVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) h q j).2.trans j.symm
  · exact (off (fun v => g ⟨v,a⟩)).trans (off a).symm

theorem changedVia (h : Path (atInput p M z) x) (q : Path x y) (g : W n y≠W n x) :
    ∃ a, New n x y a := by
  by_contra b
  exact g (funext fun s => (equalAtVia (lawForGrid:=lawForGrid)) h q (fun a => b ⟨s,a⟩))

theorem rootKnownVia (h : Path (atInput p M z) x) : Published n x [] := by
  exact Option.isSome_iff_exists.mp ((FrontierProof.finiteVia (lawForGrid:=lawForGrid)) h).1

theorem enabledParentVia (h : Path (atInput p M z) x) (q : Step x y)
    (a : New n x y (s++[i])) : ∃ c, W n x s=some (c,none) := by
  have g : Path x y := .more q (.nil _)
  have f := h.trans g
  have b : Published n x s := by
    have t : Published n y s := (PhysicalUnion.prefixPresentVia (lawForGrid:=lawForGrid)) f a.1
    by_contra o
    have u := (Fixed50.PhysicalUnion.atomic_WVia (lawForGrid:=lawForGrid)) h q a ⟨t,o⟩
    have l := congrArg List.length u
    simp at l
  obtain ⟨d,k⟩ := b
  obtain ⟨e,j⟩ := a.1
  have v := (Screen.renamedVia (lawForGrid:=lawForGrid)) p M z
  have t := ((Journal.promotedVia (lawForGrid:=lawForGrid)) v h (.nil _) k).1
  have u := ((Journal.promotedVia (lawForGrid:=lawForGrid)) v f (.nil _) j).1
  rw [target,← Numbering.atRoot] at t u
  obtain ⟨c,r⟩ := parent u
  exact ⟨c,k.trans (t.symm.trans r)⟩

theorem singleVia (h : Path (atInput p M z) x) (q : Step x y) (a : New n x y r) :
    ∃ s i c, r=s++[i] ∧ W n x s=some (c,none) ∧ W n x r=none ∧
      W n y=insert (W n x) r (Report.action (Numbering.normalized p M) i c) := by
  rcases split r with rfl|⟨s,i,rfl⟩
  · exact (a.2 ((rootKnownVia (lawForGrid:=lawForGrid)) h)).elim
  obtain ⟨c,d⟩ := (enabledParentVia (lawForGrid:=lawForGrid)) h q a
  refine ⟨s,i,c,rfl,d,off a.2,?_⟩
  have g : Path x y := .more q (.nil _)
  funext u
  by_cases b : u=s++[i]
  · subst u
    obtain ⟨e,k⟩ := a.1
    have t := ((Journal.promotedVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) (h.trans g) (.nil _) k).1
    rw [Relay.Focus.insert,ite_eq_left rfl]
    exact k.trans (t.symm.trans ((FrontierProof.realVia (lawForGrid:=lawForGrid)) h d i))
  · rw [Relay.Focus.insert,ite_eq_right b]
    exact (equalAtVia (lawForGrid:=lawForGrid)) h g (fun w => b ((Fixed50.PhysicalUnion.atomic_WVia (lawForGrid:=lawForGrid)) h q w a))

end Fixed50.Projection

-- F50ProjectPath
namespace Fixed50.Projection
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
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

theorem Log.uniqueVia (h : Path (atInput p M z) x)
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
      rw [(Fixed50.PhysicalUnion.atomic_WVia (lawForGrid:=lawForGrid)) h q a b,ih (h.trans (.more q (.nil _))) g]

theorem projectVia (h : Path (atInput p M z) x) (q : Walk x l t) :
    ∃! J, Log n x l t J := by
  suffices v : ∃ J, Log n x l t J by
    obtain ⟨J,g⟩ := v
    exact ⟨J,g,fun _ e => (Log.uniqueVia (lawForGrid:=lawForGrid)) h e g⟩
  induction q with
  | nil => exact ⟨[],.nil _⟩
  | @more x y t l g _ ih =>
    have u : Path x y := .more g (.nil _)
    obtain ⟨J,f⟩ := ih (h.trans u)
    by_cases b : W n y=W n x
    · exact ⟨J,.silent g b f⟩
    · obtain ⟨s,a⟩ := (changedVia (lawForGrid:=lawForGrid)) h u b
      exact ⟨s::J,.add g a f⟩

theorem Log.scheduleVia (h : Path (atInput p M z) x) (j : Log n x l t J) :
    Schedule (Numbering.normalized p M) (W n x) J (W n t) := by
  induction j with
  | nil => exact .endAt _
  | silent q a _ ih =>
    rw [← a]
    exact ih (h.trans (.more q (.nil _)))
  | add q a _ ih =>
    obtain ⟨s,i,c,rfl,d,b,u⟩ := (singleVia (lawForGrid:=lawForGrid)) h q a
    have v := ih (h.trans (.more q (.nil _)))
    rw [u] at v
    exact .add d b v

end Fixed50.Projection

-- F50ProjectCount
namespace Fixed50.Projection
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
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

theorem divideVia (h : Path (atInput p M z) x) (q : Path x y) (r : Path y t) :
    New n x t s ↔ New n x y s ∨ New n y t s := by
  constructor
  · intro j
    by_cases b : Published n y s
    · exact .inl ⟨b,j.2⟩
    · exact .inr ⟨j.1,b⟩
  · rintro (a|a)
    · exact ⟨(remainsVia (lawForGrid:=lawForGrid)) (h.trans q) r a.1,a.2⟩
    · exact ⟨a.1,fun v => a.2 ((remainsVia (lawForGrid:=lawForGrid)) h q v)⟩

theorem Log.changesVia (h : Path (atInput p M z) x) (j : Log n x l t J) :
    J.Nodup ∧ ∀ s, s ∈ J ↔ New n x t s := by
  induction j with
  | nil => exact ⟨List.nodup_nil,fun _ => iff_of_false (List.not_mem_nil) (fun u => u.2 u.1)⟩
  | @silent x y t l J q e g ih =>
    have u : Path x y := .more q (.nil _)
    obtain ⟨d,k⟩ := ih (h.trans u)
    refine ⟨d,fun s => ?_⟩
    rw [k s,(divideVia (lawForGrid:=lawForGrid)) h u g.path]
    exact ⟨Or.inr,fun a => a.elim (fun v => (differs v e).elim) id⟩
  | @add x y t l s J q a g ih =>
    have u : Path x y := .more q (.nil _)
    obtain ⟨d,k⟩ := ih (h.trans u)
    refine ⟨List.nodup_cons.mpr ⟨fun f => ((k s).mp f).2 a.1,d⟩,fun r => ?_⟩
    rw [List.mem_cons,k r,(divideVia (lawForGrid:=lawForGrid)) h u g.path]
    have eq : r=s ↔ New n x y r :=
      ⟨fun b => b.symm ▸ a,fun b => (Fixed50.PhysicalUnion.atomic_WVia (lawForGrid:=lawForGrid)) h q b a⟩
    rw [eq]

theorem permutationVia (h : Path (atInput p M z) x) (r : Log n x l a J)
    (t : Log n x k b K) (e : W n a=W n b) : J.Perm K := by
  obtain ⟨u,j⟩ := (Log.changesVia (lawForGrid:=lawForGrid)) h r
  obtain ⟨v,q⟩ := (Log.changesVia (lawForGrid:=lawForGrid)) h t
  apply (List.perm_ext_iff_of_nodup u v).mpr
  intro s
  rw [j,q]
  unfold New Published
  rw [e]

theorem costLogVia (h : Path (atInput p M z) x) {i : Nat} (q : Cube.Cost i x y) :
    ∃ l J, Log n x l y J ∧ l.length=i := by
  suffices v : ∃ l, Walk x l y ∧ l.length=i by
    obtain ⟨l,w,f⟩ := v
    obtain ⟨J,g,_⟩ := (projectVia (lawForGrid:=lawForGrid)) h w
    exact ⟨l,J,g,f⟩
  clear h
  induction q with
  | nil => exact ⟨[],.nil _,rfl⟩
  | go a _ ih =>
    obtain ⟨l,w,e⟩ := ih
    exact ⟨_::l,.more a w,congrArg Nat.succ e⟩

theorem lowerVia (h : Path (atInput p M z) x) (r : Log n x l a J) {i : Nat}
    (c : Cube.Cost i x b) (e : W n a=W n b) : J.length≤i := by
  obtain ⟨k,K,t,g⟩ := (costLogVia (lawForGrid:=lawForGrid)) h c
  rw [((permutationVia (lawForGrid:=lawForGrid)) h r t e).length_eq,←g]
  exact t.bound

end Fixed50.Projection

-- F50ProjectLaw
namespace Fixed50.Projection
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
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

theorem languagesVia (h : Path (atInput p M z) x) :
    Schedule (Numbering.normalized p M) (W n x) J U ↔
      ∃ l y, Log n x l y J ∧ W n y=U := by
  constructor
  · intro d
    obtain ⟨y,a,e,_⟩ := (FrontierProof.orderedVia (lawForGrid:=lawForGrid)) h d
    obtain ⟨l,t⟩ := collect a
    exact ⟨l,y,t,e⟩
  · rintro ⟨l,y,k,rfl⟩
    exact (Log.scheduleVia (lawForGrid:=lawForGrid)) h k

theorem normalizeVia (h : Path (atInput p M z) x)
    (k : Walk x l t) :
    ∃ J, Log n x l t J ∧ J.Nodup ∧ J.length≤l.length ∧
      (∀ s, s ∈ J ↔ New n x t s) ∧
      (∀ K, Log n x l t K → K=J) ∧
      (∀ k b K, Log n x k b K → W n b=W n t → K.Perm J) ∧
      (∀ j b, Cube.Cost j x b → W n b=W n t → J.length≤j) ∧
      Schedule (Numbering.normalized p M) (W n x) J (W n t) ∧
      ∃ y, Ordered n x J y ∧ W n y=W n t ∧ V n y=W n t := by
  obtain ⟨J,g,u⟩ := (projectVia (lawForGrid:=lawForGrid)) h k
  obtain ⟨d,a⟩ := (Log.changesVia (lawForGrid:=lawForGrid)) h g
  have v := (Log.scheduleVia (lawForGrid:=lawForGrid)) h g
  exact ⟨J,g,d,g.bound,a,u,fun _ _ _ r e => (permutationVia (lawForGrid:=lawForGrid)) h r g e,
    fun _ _ c e => (lowerVia (lawForGrid:=lawForGrid)) h g c e.symm,v,(FrontierProof.orderedVia (lawForGrid:=lawForGrid)) h v⟩

end Fixed50.Projection

-- F50Failure
namespace Fixed50.InnerProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Free Relay Physical
open LeftmostH (Step)
open BeaconInner (rounds)
open Relay.InnerAudit (Through count Wave innermost clean_iff inactive Covers)
open View (V W poll)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}

theorem blindVia (q : Fin n) (M : ROM.Machine n) (z : Word) (j : Nat) :
    let x := rounds (atInput q M z) j
    Through j (atInput q M z) x ∧ ¬Beacon.On x ∧ ∀ s, s≠[] →
      V n x s=none ∧ W n x s=none ∧
      ∀ k d, poll n k x s=some d → d=none := by
  intro x
  obtain ⟨g,_,_,a,u,b⟩ := obstruction (channel (file q M) z) j
  have f : Path (atInput q M z) x := g.path
  change Look.scan x=([],none) at u
  refine ⟨g,a,?_⟩
  intro s ne
  cases s with
  | nil => contradiction
  | cons i s =>
    have off (k : Nat) (d : Option (Look.Label n)) (r : poll n k x (i::s)=some d) :
        d=none := by
      rw [(View.headerVia (lawForGrid:=lawForGrid)) f,Early.localRead,Early.first] at r
      cases h : Early.search k x with
      | none => rw [h] at r; contradiction
      | some y =>
        have w := b y (Early.searchOK h)
        rw [h,Option.map_some,w] at r
        change Early.watch (ROM.zero q) k (i::s) (Contract.input (ROM.zero q) z) x=some d at r
        rw [Early.watch,u] at r
        exact (Option.some.inj r).symm
    refine ⟨?_,?_,off⟩
    · rw [(View.knowsVia (lawForGrid:=lawForGrid)) f,Look.walk,u]; rfl
    · unfold W
      split
      · rename_i h
        obtain ⟨k,e⟩ := h.choose_spec
        exact off k _ e
      · rfl

theorem defeatsVia (q : Fin n) (M : ROM.Machine n) (z s : Word) (e : s≠[]) :
    ¬ Covers (V n) (atInput q M z) s ∧ ¬ Covers (W n) (atInput q M z) s := by
  constructor <;> rintro ⟨k,f⟩ <;>
    obtain ⟨g,_,b⟩ := (blindVia (lawForGrid:=lawForGrid)) q M z k <;>
    have h := f _ (le_refl _) _ g
  · rw [(b s e).1] at h; contradiction
  · rw [(b s e).2.1] at h; contradiction

theorem childVia (q : Fin n) (M : ROM.Machine n) (z : Word) (i : Bool) :
    View.target q M z [i] =
      some (Numbering.label q (Report.action M i (Contract.input q z))) ∧
    ¬ Covers (V n) (atInput q M z) [i] ∧ ¬ Covers (W n) (atInput q M z) [i] := by
  refine ⟨?_,(defeatsVia (lawForGrid:=lawForGrid)) q M z [i] (by simp)⟩
  unfold View.target
  have hx : Forest.source M [i] (Contract.input q z) = some (Report.action M i (Contract.input q z)) :=
    Report.child (s:=[]) rfl i
  rw [hx]; rfl

theorem contrastVia (q : Fin n) (M : ROM.Machine n) (z e : Word)
    (g : LogProof.Result (M false) (Contract.input q z) e) :
    let x := atInput q M z
    (∃ k, ∀ j ≥ k, Beacon.On (Beacon.rounds x j) ∧ Interfaces.stream (Beacon.rounds x j)=e) ∧
      ∀ k, ∃ y, Through k x y ∧ ¬Beacon.On y := by
  intro x
  have h := ((Result.tapeVia (lawForGrid:=lawForGrid)) q M z (R:=LogProof.Result (M false) (Contract.input q z))
    (fun _ => Iff.rfl)).2 e
  refine ⟨h.2.2.2.2.2.2.2.2.mp g,?_⟩
  intro k
  exact ⟨_,count _ k,(avoids (channel (file q M) z) k).1⟩

end Fixed50.InnerProof

-- F50ProjectRoot
namespace Fixed50.Projection
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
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

theorem initialVia (p : Fin n) (M : ROM.Machine n) (z : Word) :
    W n (atInput p M z)=atRoot p z ∧ V n (atInput p M z)=atRoot p z := by
  let r : Path (atInput p M z) (atInput p M z) := .nil _
  have g : ∀ s, s≠[] → V n (atInput p M z) s=none ∧ W n (atInput p M z) s=none :=
    fun s k => ⟨(((InnerProof.blindVia (lawForGrid:=lawForGrid)) p M z 0).2.2 s k).1,(((InnerProof.blindVia (lawForGrid:=lawForGrid)) p M z 0).2.2 s k).2.1⟩
  have b := (View.rootVia (lawForGrid:=lawForGrid)) r
  constructor
  · funext s
    by_cases h : s=[]
    · subst s
      exact (Journal.containsVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) r _ _ b
    · rw [atRoot,ite_eq_right h]
      exact (g s h).2
  · funext s
    by_cases h : s=[]
    · subst s
      exact b
    · rw [atRoot,ite_eq_right h]
      exact (g s h).1

theorem completeVia (p : Fin n) (M : ROM.Machine n) (z : Word) (J : List Word) (U : MapAt n) :
    reaches n (atInput p M z) J U ↔
      Schedule (Numbering.normalized p M) (atRoot p z) J U := by
  rw [← ((initialVia (lawForGrid:=lawForGrid)) p M z).1]
  exact ((languagesVia (lawForGrid:=lawForGrid)) (.nil (atInput p M z))).symm

end Fixed50.Projection

-- F50Factors
namespace Fixed50.SectionProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (side atSide)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Mount Patch)
open Relay.Fibre (Live)
open Relay.Canopy (Shape Extends)
open Relay.Forest (has)
open Fixed50.FrontierProof (MapAt Guide Wing Fixed Pair direct arrange)
open LeftmostH (Step)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {L R A B : Shape}
variable {T : Task p M}

theorem decideSideVia (k : T.read=side p c) (h : Wing p M c i x)
    {e} (d : spot p c x=some e) : Outcome T x := by
  cases e with
  | inl w =>
    left
    exact ⟨c,w,by funext s;rw [k,side,d]⟩
  | inr j =>
    right
    obtain ⟨g,f⟩ := h.editVia (lawForGrid:=lawForGrid) d
    refine ⟨j,g,?_⟩
    intro y r
    funext s
    rw [k,side,f y r]
    rfl

theorem beginAtVia (T : Task p M) : ∃ a b, Start T a b ∧ Outcome T b := by
  rcases T.origin with ⟨c,k,h⟩|⟨c,i,k,h⟩
  · have u : T.read T.start []=some (c,none) := by rw [k];rfl
    exact ⟨_,_,existing ⟨_,u⟩,.inr ⟨c,h,fun _ _ => congrFun k _⟩⟩
  cases d : spot p c T.start with
  | some e =>
    have u : ∃ b, T.read T.start []=some b := by
      rw [k,side,d]
      cases e <;> exact ⟨_,rfl⟩
    exact ⟨_,_,existing u,(decideSideVia (lawForGrid:=lawForGrid)) k h d⟩
  | none =>
    obtain ⟨a,b,e,f,j,_,g,q,l,o,r⟩ := h.primeVia (lawForGrid:=lawForGrid) T.fixed d
    have path := f.trans (.more (headStep j) (.nil _))
    refine ⟨a,b,⟨f,g,?_,.more (headStep j) (.nil _),q,?_,?_,fun _ => j⟩,
      (decideSideVia (lawForGrid:=lawForGrid)) k (h.down path) o⟩
    · funext s
      simp only [k,side,d,l]
    · rw [k,side,o]
      cases e <;> exact ⟨_,rfl⟩
    · rintro (_|⟨bit,w⟩) nonempty
      · contradiction
      · cases e <;> simp [k,side,terminal,walk,d,o,r]

theorem exposeVia (q : Fixed p M b) (g : Outcome T b) : ∃ e, Expose T b e := by
  rcases g with h|⟨c,k,t⟩
  · exact ⟨.endAt,h⟩
  obtain ⟨v,a,d,l,h,r,m,f,u,w,g,j⟩ := (Fixed50.FrontierProof.arrangeVia (lawForGrid:=lawForGrid)) k q
  have eq := m.1
  subst v
  refine ⟨.children (arm u g) (arm w j) l,h,m,?_,?_⟩
  · change T.read (duo a d l)=T.read b
    rw [t _ h,t _ (.nil _)]
    exact (funext r).symm
  · intro x y e z
    obtain ⟨i,k⟩ := m.change e z
    change T.read (duo x y l) []=T.read b [] ∧
      (∀ s, T.read (duo x y l) (false::s)=side p c x s) ∧
      ∀ s, T.read (duo x y l) (true::s)=side p c y s
    rw [t _ (h.trans k),t _ (.nil _)]
    exact ⟨rfl,atSide i false,atSide i true⟩

theorem localExistsVia (T : Task p M) : Nonempty (Local T) := by
  obtain ⟨a,b,g,h⟩ := (beginAtVia (lawForGrid:=lawForGrid)) T
  obtain ⟨r,t⟩ := (exposeVia (lawForGrid:=lawForGrid)) g.2.2.2.2.1 h
  exact ⟨a,b,r,g,t⟩

def chooseLocalVia (T : Task p M) : Local T := Classical.choice ((localExistsVia (lawForGrid:=lawForGrid)) T)

end

end Fixed50.SectionProof

-- F50Render
namespace Fixed50.SectionProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (side atSide)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Mount Patch)
open Relay.Fibre (Live)
open Relay.Canopy (Shape Extends)
open Relay.Forest (has)
open Fixed50.FrontierProof (MapAt Guide Wing Fixed Pair direct arrange)
open LeftmostH (Step)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {L R A B : Shape}
variable {T D E : Task p M} {U : MapAt n} {S : Shape} {e : Label n}

def renderVia : Shape → Task p M → Tree
  | .leaf,T => ((chooseLocalVia (lawForGrid:=lawForGrid)) T).before
  | .fork l r,T =>
    match ((chooseLocalVia (lawForGrid:=lawForGrid)) T).children with
    | .endAt => ((chooseLocalVia (lawForGrid:=lawForGrid)) T).paid
    | .children a b t => duo (renderVia l a) (renderVia r b) t

theorem goodVia (S : Shape) (T : Task p M) : Good T S ((renderVia (lawForGrid:=lawForGrid)) S T) := by
  induction S generalizing T with
  | leaf => exact Good.leaf ((chooseLocalVia (lawForGrid:=lawForGrid)) T).first
  | fork L R ih jh =>
    rw [renderVia]
    generalize (chooseLocalVia (lawForGrid:=lawForGrid)) T = C
    rcases C with ⟨a,b,k,h,f⟩
    cases k with
    | endAt => exact Good.finalSlot h f
    | children d e l => exact Good.pair h f (ih d) (jh e)

theorem laterPaidVia (T : Task p M) (L R : Shape) :
    Path ((chooseLocalVia (lawForGrid:=lawForGrid)) T).paid ((renderVia (lawForGrid:=lawForGrid)) (.fork L R) T) := by
  rw [renderVia]
  generalize (chooseLocalVia (lawForGrid:=lawForGrid)) T = C
  rcases C with ⟨a,b,k,h,f⟩
  cases k with
  | endAt => exact .nil _
  | children d e l =>
    obtain ⟨z,m,_,_⟩ := f
    exact z.trans (m.change ((goodVia (lawForGrid:=lawForGrid)) L d).path ((goodVia (lawForGrid:=lawForGrid)) R e).path).2

theorem forwardVia (h : Extends L R) (T : Task p M) : Path ((renderVia (lawForGrid:=lawForGrid)) L T) ((renderVia (lawForGrid:=lawForGrid)) R T) := by
  induction h generalizing T with
  | leaf s =>
    cases s with
    | leaf => exact .nil _
    | fork u v => exact ((chooseLocalVia (lawForGrid:=lawForGrid)) T).first.2.2.2.1.trans ((laterPaidVia (lawForGrid:=lawForGrid)) T u v)
  | fork _ _ ih jh =>
    rw [renderVia,renderVia]
    cases ((chooseLocalVia (lawForGrid:=lawForGrid)) T).children with
    | endAt => exact .nil _
    | children d e l => exact under ((ih d).pair (jh e)) (same l)

end

end Fixed50.SectionProof

-- F50Instant
namespace Fixed50.SectionProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (side atSide)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Mount Patch)
open Relay.Fibre (Live)
open Relay.Canopy (Shape Extends)
open Relay.Forest (has)
open Fixed50.FrontierProof (MapAt Guide Wing Fixed Pair direct arrange)
open LeftmostH (Step)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {L R A B : Shape}
open Contract (chain)
open Relay.Ladder (Add)
variable {T D E : Task p M} {U : MapAt n} {S : Shape} {e : Label n}

theorem immediateVia (T : Task p M) (a : T.read ((renderVia (lawForGrid:=lawForGrid)) .leaf T) []=none) :
    Instant T [] ((renderVia (lawForGrid:=lawForGrid)) .leaf T) ((renderVia (lawForGrid:=lawForGrid)) (.fork .leaf .leaf) T) := by
  obtain ⟨_,_,_,_,q,_,_,h⟩ := ((chooseLocalVia (lawForGrid:=lawForGrid)) T).first
  refine ⟨_,headStep (h a),(laterPaidVia (lawForGrid:=lawForGrid)) _ _ _,q,?_⟩
  rw [renderVia]
  generalize (chooseLocalVia (lawForGrid:=lawForGrid)) T = C
  rcases C with ⟨x,y,k,f,g⟩
  cases k with
  | endAt => rfl
  | children d e l =>
    obtain ⟨_,_,_,b⟩ := g
    exact (b _ _ ((goodVia (lawForGrid:=lawForGrid)) .leaf d).path ((goodVia (lawForGrid:=lawForGrid)) .leaf e).path).1.symm

theorem instantVia (h : Add s L R) (T : Task p M)
    (off : T.read ((renderVia (lawForGrid:=lawForGrid)) L T) s=none) (on : T.read ((renderVia (lawForGrid:=lawForGrid)) R T) s=some e) :
    Instant T s ((renderVia (lawForGrid:=lawForGrid)) L T) ((renderVia (lawForGrid:=lawForGrid)) R T) := by
  induction h generalizing T with
  | root => exact (immediateVia (lawForGrid:=lawForGrid)) T off
  | @left s u v r d ih =>
    rw [renderVia] at off on
    rw [renderVia,renderVia]
    generalize (chooseLocalVia (lawForGrid:=lawForGrid)) T = C at off on ⊢
    rcases C with ⟨a,b,k,g,f⟩
    cases k with
    | endAt => have hx := off.symm.trans on; contradiction
    | children j w l =>
      exact firstLeft g.2.2.2.2.1 f ((goodVia (lawForGrid:=lawForGrid)) u j) ((goodVia (lawForGrid:=lawForGrid)) v j) ((goodVia (lawForGrid:=lawForGrid)) r w) (ih j) off on
  | @right s u v r d ih =>
    rw [renderVia] at off on
    rw [renderVia,renderVia]
    generalize (chooseLocalVia (lawForGrid:=lawForGrid)) T = C at off on ⊢
    rcases C with ⟨a,b,k,g,f⟩
    cases k with
    | endAt => have hx := off.symm.trans on; contradiction
    | children j w l =>
      exact firstRight g.2.2.2.2.1 f ((goodVia (lawForGrid:=lawForGrid)) u w) ((goodVia (lawForGrid:=lawForGrid)) v w) ((goodVia (lawForGrid:=lawForGrid)) r j) (ih w) off on

end

end Fixed50.SectionProof

-- F50Coherent
namespace Fixed50.SectionProof
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (side atSide)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Mount Patch)
open Relay.Fibre (Live)
open Relay.Canopy (Shape Extends)
open Relay.Forest (has)
open Fixed50.FrontierProof (MapAt Guide Wing Fixed Pair direct arrange)
open LeftmostH (Step)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {L R A B : Shape}
open Fixed50.View (W V target)
open Fixed50.FrontierProof (domain restrict readAt fixedStart)
open Relay.Forest (Includes Request)
open Relay.Ladder (Add)

theorem setupVia (h : Path (atInput p M z) x) :
    ∃ T, From p M x T := by
  obtain ⟨y,k,r,e,_⟩ := (Sites.canonicalVia (lawForGrid:=lawForGrid)) ((Screen.localLawVia (lawForGrid:=lawForGrid)) p M z) h
  have b := h.trans r
  let a := ROM.zero p
  let N := Numbering.normalized p M
  have t : Path (atInput a N z) y := by rw [View.normalized] at b;exact b
  exact ⟨root (((FrontierProof.rootVia (lawForGrid:=lawForGrid)) a N z).down t) ((Fixed50.FrontierProof.fixedStartVia (lawForGrid:=lawForGrid)) a N z t k.settled),
    r,e.trans ((Fixed50.FrontierProof.readAtVia (lawForGrid:=lawForGrid)) b),fun _ j => (Fixed50.FrontierProof.readAtVia (lawForGrid:=lawForGrid)) (b.trans j)⟩
variable {T : Task (ROM.zero p) (Numbering.normalized p M)}

theorem exactReadVia (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Includes (domain n x) (has L)) :
    V n ((renderVia (lawForGrid:=lawForGrid)) L T)=restrict p M z (has L) := by
  have g := (goodVia (lawForGrid:=lawForGrid)) L T
  have q := h.trans (f.1.trans g.path)
  have incl : View.Includes (T.read ((renderVia (lawForGrid:=lawForGrid)) L T)) (target p M z) := by
    rw [← f.2.2 _ g.path]
    exact fun _ _ d => ((Journal.directVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) q (.nil _) d).1
  rw [f.2.2 _ g.path]
  funext s
  cases a : has L s with
  | false =>
    rw [g.off s a,← f.2.1,restrict,a]
    cases e : W n x s with
    | none => rfl
    | some j =>
      have t := k s (Option.isSome_iff_exists.mpr ⟨j,e⟩)
      rw [a] at t
      contradiction
  | true =>
    rw [restrict,a]
    change T.read ((renderVia (lawForGrid:=lawForGrid)) L T) s=target p M z s
    cases t : target p M z s with
    | some d => exact g.on _ (active p M z) incl s d a t
    | none =>
      cases u : T.read ((renderVia (lawForGrid:=lawForGrid)) L T) s with
      | none => rfl
      | some e => exact (incl s e u).symm.trans t

theorem observedVia (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) : domain n ((renderVia (lawForGrid:=lawForGrid)) L T)=has L := by
  funext s
  have g := (goodVia (lawForGrid:=lawForGrid)) L T
  have q := h.trans (f.1.trans g.path)
  rw [domain,(View.equalVia (lawForGrid:=lawForGrid)) q g.fixed.2,(exactReadVia (lawForGrid:=lawForGrid)) h f k.1,restrict]
  cases a : has L s with
  | false => rfl
  | true =>
    obtain ⟨e,j⟩ := k.2 s a
    rw [j]
    rfl

theorem reflectOrderVia (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) (u : Allowed p M z x R)
    (r : Path ((renderVia (lawForGrid:=lawForGrid)) L T) ((renderVia (lawForGrid:=lawForGrid)) R T)) : Includes (has L) (has R) := by
  rw [← (observedVia (lawForGrid:=lawForGrid)) h f k,← (observedVia (lawForGrid:=lawForGrid)) h f u]
  intro s j
  obtain ⟨e,b⟩ := Option.isSome_iff_exists.mp j
  have q := h.trans (f.1.trans ((goodVia (lawForGrid:=lawForGrid)) L T).path)
  exact Option.isSome_iff_exists.mpr ⟨e,((Journal.promotedVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M z) q r b).2⟩

theorem pinnedVia (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) (u : Allowed p M z x R) (d : Add s L R) :
    ∃ b, Step ((renderVia (lawForGrid:=lawForGrid)) L T) b ∧ Path b ((renderVia (lawForGrid:=lawForGrid)) R T) ∧ Patch b b ∧
      V n b=V n ((renderVia (lawForGrid:=lawForGrid)) R T) := by
  have v := (goodVia (lawForGrid:=lawForGrid)) L T
  have w := (goodVia (lawForGrid:=lawForGrid)) R T
  obtain ⟨e,t⟩ := u.2 s d.new.2
  have off : T.read ((renderVia (lawForGrid:=lawForGrid)) L T) s=none := by
    rw [← f.2.2 _ v.path,(exactReadVia (lawForGrid:=lawForGrid)) h f k.1,restrict,d.new.1]; rfl
  have j : T.read ((renderVia (lawForGrid:=lawForGrid)) R T) s=some e := by
    rw [← f.2.2 _ w.path,(exactReadVia (lawForGrid:=lawForGrid)) h f u.1,restrict,d.new.2,t]; rfl
  obtain ⟨b,i,q,g,y⟩ := (instantVia (lawForGrid:=lawForGrid)) d T off j
  have a := v.path.trans (.more i (.nil _))
  have law := (Screen.renamedVia (lawForGrid:=lawForGrid)) p M z
  have old := h.trans (f.1.trans v.path)
  refine ⟨b,i,q,g.2,?_⟩
  funext l
  by_cases m : l=s
  · subst l
    rw [f.2.2 _ a,f.2.2 _ w.path,y]
  have equal : V n ((renderVia (lawForGrid:=lawForGrid)) R T) l=V n ((renderVia (lawForGrid:=lawForGrid)) L T) l := by
    simp only [(exactReadVia (lawForGrid:=lawForGrid)) h f k.1,(exactReadVia (lawForGrid:=lawForGrid)) h f u.1,restrict,d.only _ m]
  cases t : V n b l with
  | some e =>
    exact ((Journal.retainedVia (lawForGrid:=lawForGrid)) law (h.trans (f.1.trans a)) q _ _ t).symm
  | none =>
    rw [equal]
    cases b' : V n ((renderVia (lawForGrid:=lawForGrid)) L T) l with
    | none => rfl
    | some e => exact t.symm.trans ((Journal.retainedVia (lawForGrid:=lawForGrid)) law old (.more i (.nil _)) _ _ b')

theorem singleChangeVia (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) (u : Allowed p M z x R) (d : Add s L R) :
    ∃ b, Step ((renderVia (lawForGrid:=lawForGrid)) L T) b ∧ Path b ((renderVia (lawForGrid:=lawForGrid)) R T) ∧
      ∀ y, Path b y → Path y ((renderVia (lawForGrid:=lawForGrid)) R T) →
        V n y=V n ((renderVia (lawForGrid:=lawForGrid)) R T) ∧ W n y=V n ((renderVia (lawForGrid:=lawForGrid)) R T) := by
  obtain ⟨b,i,q,g,e⟩ := (pinnedVia (lawForGrid:=lawForGrid)) h f k u d
  have law := (Screen.renamedVia (lawForGrid:=lawForGrid)) p M z
  have r := (h.trans (f.1.trans ((goodVia (lawForGrid:=lawForGrid)) L T).path)).trans (.more i (.nil _))
  have endEq := (View.equalVia (lawForGrid:=lawForGrid)) (r.trans q) ((goodVia (lawForGrid:=lawForGrid)) R T).fixed.2
  refine ⟨b,i,q,?_⟩
  intro y j l
  have v : V n y=V n ((renderVia (lawForGrid:=lawForGrid)) R T) := by
    funext a
    cases t : V n y a with
    | some m => exact ((Journal.retainedVia (lawForGrid:=lawForGrid)) law (r.trans j) l _ _ t).symm
    | none =>
      rw [← e]
      cases u : V n b a with
      | none => rfl
      | some m => exact t.symm.trans ((Journal.retainedVia (lawForGrid:=lawForGrid)) law r j _ _ u)
  refine ⟨v,?_⟩
  funext a
  cases t : W n y a with
  | some m => exact ((congrFun endEq a).symm.trans ((Journal.promotedVia (lawForGrid:=lawForGrid)) law (r.trans j) l t).2).symm
  | none =>
    rw [← v]
    cases u : V n y a with
    | none => rfl
    | some m => exact t.symm.trans ((Journal.containsVia (lawForGrid:=lawForGrid)) law (r.trans j) _ _ u)

theorem prefix_sectionVia (h : Path (atInput p M z) x) :
    ∃ F : Shape → Tree,
      (∀ L, Includes (domain n x) (has L) →
        Path x (F L) ∧ Patch (F L) (F L) ∧
        W n (F L)=V n (F L) ∧ V n (F L)=restrict p M z (has L)) ∧
      (∀ L R, Includes (has L) (has R) → Path (F L) (F R)) ∧
      (∀ L R, Allowed p M z x L → Allowed p M z x R →
        (Path (F L) (F R) ↔ Includes (has L) (has R))) ∧
      (∀ L R s, Allowed p M z x L → Allowed p M z x R → Add s L R →
        ∃ b, Step (F L) b ∧ Path b (F R) ∧
          ∀ y, Path b y → Path y (F R) → V n y=V n (F R) ∧ W n y=V n (F R)) := by
  obtain ⟨T,f⟩ := (setupVia (lawForGrid:=lawForGrid)) h
  refine ⟨fun L => (renderVia (lawForGrid:=lawForGrid)) L T,?_,fun _ _ d => (forwardVia (lawForGrid:=lawForGrid)) (Forest.inclusion d) T,
    fun _ _ k u => ⟨(reflectOrderVia (lawForGrid:=lawForGrid)) h f k u,fun d => (forwardVia (lawForGrid:=lawForGrid)) (Forest.inclusion d) T⟩,
    fun _ _ _ k u d => (singleChangeVia (lawForGrid:=lawForGrid)) h f k u d⟩
  intro L j
  have g := (goodVia (lawForGrid:=lawForGrid)) L T
  have a := f.1.trans g.path
  exact ⟨a,g.fixed.2,(View.equalVia (lawForGrid:=lawForGrid)) (h.trans a) g.fixed.2,(exactReadVia (lawForGrid:=lawForGrid)) h f j⟩

end

end Fixed50.SectionProof

-- F50Addresses
namespace Fixed50.PhysicalUnion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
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
open Fixed50.Residue (Unrestricted one)
open Fixed50.View (W)
variable {C : Colors} {m : Mask} {j₀ : Nat}

theorem physical_unionVia (h : Path (atInput p M z) x)
    (q : Independent x C) (m : Mask) (s : Word) (e : Label n) :
    W n (applyAt x C m) s=some e ↔ W n x s=some e ∨
      ∃ (a : Word) (i : Nat), C a=some i ∧ m i=true ∧
        W n (applyAt x C (one i)) s=some e := by
  obtain ⟨d,j,f,k⟩ := paint q
  rw [(union_WVia (lawForGrid:=lawForGrid)) h j f]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,o,w,t⟩
    obtain ⟨a,u⟩ := (k i).mp o
    exact ⟨a,i,u,w,t⟩
  · rintro ⟨a,i,o,w,t⟩
    exact ⟨i,(k i).mpr ⟨a,o⟩,w,t⟩

end Fixed50.PhysicalUnion

-- F50Waves
namespace Fixed50.Waves
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Free Physical
open Relay.Interleaved (Across realize)
open Relay.InnerAudit (Through)
open Fixed50.Deadline (Route LocalFair WeakFair)
open Fixed50.Journal (Agree)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {data : Word}
  {x y : Tree} {g : Nat → Tree}

theorem singleVia (p : Fin n) (M : ROM.Machine n) (data s : Word) :
    ∃ k t, Route k (atInput p M data) t ∧
      (∀ y, Path t y → Agree p M data y s) ∧
      (∀ j ≥ k, ∀ x y, Path (atInput p M data) x → Across j x y → Agree p M data y s) ∧
      (∀ g : Nat → Tree, LocalFair g → Path (atInput p M data) (g 0) →
        ∃ i, ∀ j ≥ i, Agree p M data (g j) s) := by
  obtain ⟨t,⟨k,d⟩,e⟩ := (Journal.destinationVia (lawForGrid:=lawForGrid)) ((Screen.renamedVia (lawForGrid:=lawForGrid)) p M data) s
  refine ⟨k,t,d,e,fun _ l _ _ h a => e _ (d.budget h l a),?_⟩
  intro f fair h
  obtain ⟨i,_,u⟩ := d.eventually fair h
  exact ⟨i,fun _ r => e _ (u.trans (Beacon.span fair.1 r))⟩

theorem depthVia (p : Fin n) (M : ROM.Machine n) (data : Word) (m : Nat) :
    ∃ k, ∀ j ≥ k, ∀ x y, Path (atInput p M data) x → Across j x y →
      ∀ s : Word, s.length≤m → Agree p M data y s := by
  let P (j : Nat) (s : Word) :=
    ∀ x y, Path (atInput p M data) x → Across j x y → Agree p M data y s
  have b (s : Word) : ∃ k, ∀ j ≥ k, P j s := by
    obtain ⟨k,_,_,_,e,_⟩ := (singleVia (lawForGrid:=lawForGrid)) p M data s
    exact ⟨k,e⟩
  obtain ⟨k,d⟩ := finite b m id
  exact ⟨k,fun j l x y h a s r => d j l s r x y h a⟩

theorem eventualVia (m : Nat) (fair : LocalFair g) (h : Path (atInput p M data) (g 0)) :
    ∃ k, ∀ j ≥ k, ∀ s : Word, s.length≤m → Agree p M data (g j) s := by
  apply finite (P:=fun j s => Agree p M data (g j) s) _ m id
  intro s
  obtain ⟨_,_,_,_,_,e⟩ := (singleVia (lawForGrid:=lawForGrid)) p M data s
  exact e g fair h

theorem separationVia (p : Fin n) (M : ROM.Machine n) (data : Word) (i : Bool) :
    let x := atInput p M data
    let d := Numbering.label p (Report.action M i (Contract.input p data))
    ∃ k, ∀ j ≥ k,
      (∀ y, Across j x y → View.V n y [i]=some d ∧ View.W n y [i]=some d) ∧
      (∃ y, Across j x y ∧ Through j x y) ∧
      (∃ z, Through j x z ∧ View.V n z [i]=none ∧ View.W n z [i]=none ∧ ¬Across j x z) := by
  intro x d
  obtain ⟨k,h⟩ := (depthVia (lawForGrid:=lawForGrid)) p M data 1
  refine ⟨k,?_⟩
  intro j l
  have f : ∀ y, Across j x y → View.V n y [i]=some d ∧ View.W n y [i]=some d := by
    intro y a
    obtain ⟨b,c⟩ := h j l x y (.nil _) a [i] (le_refl _)
    have r := ((InnerProof.childVia (lawForGrid:=lawForGrid)) p M data i).1
    exact ⟨b.trans r,c.trans r⟩
  obtain ⟨t,_,e⟩ := (InnerProof.blindVia (lawForGrid:=lawForGrid)) p M data j
  obtain ⟨r,s,_⟩ := e [i] (by simp)
  refine ⟨f,⟨_,realize x j,(realize x j).through⟩,_,t,r,s,?_⟩
  intro a
  have c := (f _ a).1
  rw [r] at c
  contradiction

end Fixed50.Waves

-- F50Spatial
namespace Fixed50.Spatial
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Physical Free
open Relay.Question (DFA found)
open Relay.Interleaved (Across)
open Fixed50.Queries (accepts)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n m : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}
  {x y : Tree} {f : Nat → Tree}

theorem seenVia (Q : DFA n m) (g : 0<n) (e : Path (atInput q M z) x)
    (a : accepts Q g x=true) :
    found Q Q.start (View.target q M z) ∧ ∀ y, Path x y → accepts Q g y=true := by
  obtain ⟨s,t,b,c⟩ := ((Screen.regularVia (lawForGrid:=lawForGrid)) Q g e).2.1.mp a
  have law := (Screen.renamedVia (lawForGrid:=lawForGrid)) q M z
  refine ⟨⟨s,t,((Journal.promotedVia (lawForGrid:=lawForGrid)) law e (.nil _) b).1,c⟩,?_⟩
  intro y h
  exact ((Screen.regularVia (lawForGrid:=lawForGrid)) Q g (e.trans h)).2.1.mpr ⟨s,t,((Journal.promotedVia (lawForGrid:=lawForGrid)) law e h b).2,c⟩

theorem deadlineVia (Q : DFA n m) (g : 0<n) (h : found Q Q.start (View.target q M z)) :
    ∃ k, ∀ j ≥ k, ∀ x y, Path (atInput q M z) x → Across j x y → accepts Q g y=true := by
  obtain ⟨s,t,a,b⟩ := h
  obtain ⟨k,_,_,_,d,_⟩ := (Waves.singleVia (lawForGrid:=lawForGrid)) q M z s
  refine ⟨k,?_⟩
  intro j u x y r l
  exact ((Screen.regularVia (lawForGrid:=lawForGrid)) Q g (r.trans l.path)).2.1.mpr
    ⟨s,t,(d j u x y r l).2.trans a,b⟩

theorem reachVia (Q : DFA n m) (g : 0<n) (e : Path (atInput q M z) x) :
    Column.Recognized (accepts Q g) ∧
    (found Q Q.start (View.target q M z) ↔ ∃ t, Path x t ∧ accepts Q g t=true) ∧
    (found Q Q.start (View.target q M z) ↔ ∃ k, ∀ j ≥ k, ∀ t, Across j x t → accepts Q g t=true) := by
  have ready := fun h => deadlineVia (lawForGrid:=lawForGrid) Q g (q:=q) (M:=M) (z:=z) h
  refine ⟨Queries.recognized Q g,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    obtain ⟨k,r⟩ := ready h
    have d := Interleaved.realize x k
    exact ⟨_,d.path,r _ le_rfl _ _ e d⟩
  · rintro ⟨t,d,a⟩
    exact ((seenVia (lawForGrid:=lawForGrid)) Q g (e.trans d) a).1
  · intro h
    obtain ⟨k,r⟩ := ready h
    exact ⟨k,fun _ l _ d => r _ l _ _ e d⟩
  · rintro ⟨k,r⟩
    have d := Interleaved.realize x k
    exact ((seenVia (lawForGrid:=lawForGrid)) Q g (e.trans d.path) (r _ le_rfl _ d)).1

end Fixed50.Spatial

-- F50Main
namespace Fixed50.Main
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Physical
open Relay.JointGraph (Both)
open Relay.Parity (encoded)
open Relay.Numeric (sync)
open Result (tree)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

theorem togetherVia {n : Nat} (T : Tape.TM n) (q : Fin n) (z : Word)
    {R : Word → Prop} (d : ∀ w, LogProof.Result T (Contract.input q z) w ↔ R w) :
    Both (atInput q (Blocks.twin T) z) R ∧ sync (atInput q (Blocks.twin T) z) R :=
  ⟨(Result.tapeVia (lawForGrid:=lawForGrid)) q (Blocks.twin T) z d,Coverage.tape lawForGrid T q z d⟩

theorem forwardVia {f : Word →. Word} (h : Partrec f) : Realizes f := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
  let T := PostBridge.compile M
  let a := PostBridge.base q
  let p := file a (Blocks.twin T)
  have both (x : Word) : Both (tree p x) (encoded f x) ∧ sync (tree p x) (encoded f x) :=
    (togetherVia (lawForGrid:=lawForGrid)) T a (Standard.input x) (R:=encoded f x)
      (fun w => (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w))
  refine ⟨n+n,T,a,fun x => Stream.decoded (both x).2,fun x => ?_⟩
  obtain ⟨b,t⟩ := both x
  exact ⟨b,t,Assembly.timing f x _ b t,physical b⟩

theorem parityOnlyVia (f : Word →. Word) : Partrec f ↔ ∃ p, byBits p f := by
  constructor
  · intro h
    obtain ⟨n,T,q,b,_⟩ := (forwardVia (lawForGrid:=lawForGrid)) h
    exact ⟨file q (Blocks.twin T),b⟩
  · rintro ⟨_,g⟩
    exact reverse g

end

end Fixed50.Main

-- F50Unified
namespace Fixed50.Unified
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Free Physical
open Relay.Early (Patch)
open Relay.Interleaved (Across)
open Fixed50.Journal (Agree)
open Fixed50.View (V W Includes target)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem observeVia {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word} {x : Tree}
    (h : Path (atInput q M z) x) : Observed q M z x := by
  have law := (Screen.renamedVia (lawForGrid:=lawForGrid)) q M z
  exact ⟨(Recall.recoverVia (lawForGrid:=lawForGrid)) h,(View.dimensionVia (lawForGrid:=lawForGrid)) h,(Journal.containsVia (lawForGrid:=lawForGrid)) law h,
    fun _ _ e => ((Journal.directVia (lawForGrid:=lawForGrid)) law h (.nil _) e).1,
    fun _ _ e => ((Journal.promotedVia (lawForGrid:=lawForGrid)) law h (.nil _) e).1,
    fun _ r => ⟨(Journal.retainedVia (lawForGrid:=lawForGrid)) law h r,fun _ _ e => ((Journal.promotedVia (lawForGrid:=lawForGrid)) law h r e).2⟩,
    (Sites.canonicalVia (lawForGrid:=lawForGrid)) ((Screen.localLawVia (lawForGrid:=lawForGrid)) q M z) h,fun m => (Journal.togetherVia (lawForGrid:=lawForGrid)) law m id h⟩

theorem everyTableVia {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) :
    Bundle q M z :=
  ⟨(Screen.activeVia (lawForGrid:=lawForGrid)) q M z,fun _ h => (observeVia (lawForGrid:=lawForGrid)) h,(Waves.depthVia (lawForGrid:=lawForGrid)) q M z,
   fun _ f h m => (Waves.eventualVia (lawForGrid:=lawForGrid)) m f h,(InnerProof.childVia (lawForGrid:=lawForGrid)) q M z⟩

end

end Fixed50.Unified

-- F50Above
namespace Fixed50.Conclusion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Free Physical
open LeftmostH (Step)
open Relay.Early (Seek Patch)
open Relay.Look (arms scan Label)
open Relay.Question (DFA found)
open Relay.Interleaved (Across)
open Relay.InnerAudit (Through)
open Relay.Canopy (Shape)
open Relay.Forest (has Includes)
open Relay.Ladder (Add)
open Fixed50.Cube (Layout Mask idle Cost Incl gap publish)
open Fixed50.View (W V target)
open Fixed50.FrontierProof (Eligible Answers domain restrict MapAt)
open Fixed50.PhysicalUnion (Colors Independent applyAt New)
open Fixed50.Residue (one)
open Fixed50.SectionProof (Allowed)
open Fixed50.Projection (Log Walk reaches atRoot)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem aboveVia {n : Nat} {p : Fin n} {M : ROM.Machine n} {z : Word} {x : Tree}
    (h : Path (atInput p M z) x) : Above p M z x := by
  refine ⟨(Unified.observeVia (lawForGrid:=lawForGrid)) h,?_,?_,fun _ c m s e => (PhysicalUnion.physical_unionVia (lawForGrid:=lawForGrid)) h c m s e,
    fun _ f _ _ a b => (PhysicalUnion.atomic_WVia (lawForGrid:=lawForGrid)) h f a b,
    fun _ d v => (FrontierProof.hypercubeVia (lawForGrid:=lawForGrid)) h d v,(SectionProof.prefix_sectionVia (lawForGrid:=lawForGrid)) h,
    fun _ _ k => (Projection.normalizeVia (lawForGrid:=lawForGrid)) h k,fun _ _ => ((Projection.languagesVia (lawForGrid:=lawForGrid)) h).symm⟩
  · intro m Q g
    have r := (Screen.regularVia (lawForGrid:=lawForGrid)) Q g h
    exact ⟨r.1,r.2.1,((Spatial.reachVia (lawForGrid:=lawForGrid)) Q g h).2⟩
  · let Q : DFA n 1 := ⟨⟨0,by decide⟩,fun d _ => d,fun _ _ _ => false⟩
    exact ((Screen.regularVia (lawForGrid:=lawForGrid)) Q (Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt) h).2.2

end

end Fixed50.Conclusion

-- F50Network
namespace Fixed50.Conclusion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Free Physical
open Relay.Early (Seek)
open Relay.Look (arms scan)
open Relay.Interleaved (Across)
open Relay.InnerAudit (Through)
open Fixed50.View (W V)
open Fixed50.Projection (reaches atRoot)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

theorem networkVia {n : Nat} (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Network p M z :=
  ⟨(Unified.everyTableVia (lawForGrid:=lawForGrid)) p M z, (Projection.initialVia (lawForGrid:=lawForGrid)) p M z, fun _ h => (aboveVia (lawForGrid:=lawForGrid)) h,
    fun _ _ _ _ h s a => (Screen.local_head_budgetVia (lawForGrid:=lawForGrid)) h s a, (Projection.completeVia (lawForGrid:=lawForGrid)) p M z,
    (Waves.separationVia (lawForGrid:=lawForGrid)) p M z, (InnerProof.contrastVia (lawForGrid:=lawForGrid)) p M z⟩

end

end Fixed50.Conclusion

-- F50Observable
namespace Fixed50.Observable
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Physical Free
open Beacon (On detect)
open Growth (leaves)
open Relay.Parity (encoded)
open Relay.JointGraph (Both)
open LinearBridge (literal)
open Fixed50.Result (tree)
open Fixed50.Main (transduce)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288
variable {a t u v : Tree} {i j : Nat} {f : Word →. Word} {x y w p : Word}

theorem universalVia (f : Word →. Word) : Partrec f ↔ Statement f := by
  constructor
  · intro g
    obtain ⟨n,T,q,s⟩ := (Main.forwardVia (lawForGrid:=lawForGrid)) g
    refine ⟨n,T,q,?_⟩
    intro p x
    obtain ⟨a,b,t,_⟩ := s.2 x
    exact ⟨Physical.fold _,(physicalSize p x).1,(physicalSize p x).2,output a b t⟩
  · rintro ⟨n,T,q,s⟩
    let p := file q (Blocks.twin T)
    have g (x) : Computes (tree p x) f x := (s x).2.2.2
    exact reverse (p:=p) (fun x => (g x).active) (fun x => (g x).finiteState)

end

end Fixed50.Observable

-- F50Candidate
namespace Fixed50.Candidate
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Free Physical
open Fixed50.Result (tree)
open Fixed50.Observable (Computes)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

theorem criterionVia (f : Word →. Word) : Partrec f ↔ Realizes f := by
  constructor
  · intro h
    obtain ⟨n,T,q,s⟩ := ((Observable.universalVia (lawForGrid:=lawForGrid)) f).mp h
    refine ⟨n,T,q,?_⟩
    intro x
    obtain ⟨folded,size,height,g⟩ := s x
    exact ⟨compiled q T x,Source.programLength q T,folded,⟨size,height⟩,Fixed50.loading _ _,g,
      (Unified.everyTableVia (lawForGrid:=lawForGrid)) q (Blocks.twin T) (Standard.input x)⟩
  · rintro ⟨n,T,q,g⟩
    apply ((Observable.universalVia (lawForGrid:=lawForGrid)) f).mpr
    refine ⟨n,T,q,?_⟩
    intro p x
    exact ⟨(g x).folded,(g x).size.1,(g x).size.2,(g x).functional⟩

end

end Fixed50.Candidate

-- F50OneTable
namespace Fixed50.Index
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Observable (Computes)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

theorem oneTableVia :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Primrec₂ (encodeAt p) ∧
      (∀ w, Candidate.SameSeed q T interpreter w) ∧
      AllCodes p ∧
      ∀ f : Word →. Word, Partrec f ↔
        ∃ c : Code, ∀ x, Computes (tree p (frame c x)) f x := by
  obtain ⟨n,T,q,s⟩ := ((Candidate.criterionVia (lawForGrid:=lawForGrid)) interpreter).mp interpreterRec
  let p := file q (Blocks.twin T)
  have t : AllCodes p := fun c x =>
    rebase (s (frame c x)).functional (evalAt c x)
  exact ⟨n,T,q,joint p,s,t,indexedFunction t⟩

end

end Fixed50.Index

-- F50AllTypes
namespace Fixed50.Transport
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (AllCodes frame represents)
open Fixed50.Result (tree)
open Fixed50.Observable (Computes StreamGraph)
open Fixed50.Hardness (Signals validation visible flatFree)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem fixedVia :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d : Code),
      let p := file q (Blocks.twin T)
      (∀ w, Candidate.SameSeed q T Index.interpreter w) ∧
      Primrec₂ (Index.encodeAt p) ∧ Interface p d := by
  obtain ⟨n,T,q,u,v,g,_⟩ := (Index.oneTableVia (lawForGrid:=lawForGrid))
  obtain ⟨d,a⟩ := Index.indexOf Description.computable
  exact ⟨n,T,q,d,v,u,assemble ⟨g,a⟩⟩

end

end Fixed50.Transport

-- F50PriceBound
namespace Fixed50.Price
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Bare.Tree Relay Physical Boundaries Engine Drive Stacks
open Safety (cursor)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem actualPrefixVia {p z : Word} {js : List Nat} {s : Config}
    (j : Journey (start p z) js s) :
    ∃ k y r, 13 + amount (depth (channel p z)) js ≤ k ∧
      Beacon.Trace k (seed (channel p z)) (wrapped (channel p z) y) ∧ At rows s r y := by
  obtain ⟨_,a,t⟩ := startAt p z
  obtain ⟨m,y,r,b,e,u⟩ := duration lawForGrid j t
  rw [initialMass] at b
  have ar := Simulation.active u.forget
  have g := BinaryShell.liftTrace controller (Safety.body (channel p z)) (a.comp e) ar
  have ar' : 3 ≤ LeftmostH.ar (app y (BinaryShell.residue controller (Safety.body (channel p z)))) :=
    Nat.le_trans ar (Nat.le_succ _)
  exact ⟨1+(2+(10+m)),y,r,by omega,Boot.liftTrace g ar',u⟩

theorem earliestVia {p z : Word} {js : List Nat} {s : Config} {i : Nat} {x : Tree}
    (j : Journey (start p z) js s)
    (e : orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x)
    (h : Beacon.On x) :
    13 + amount (depth (channel p z)) js ≤ i := by
  obtain ⟨n,y,_,b,t,_⟩ := (actualPrefixVia (lawForGrid:=lawForGrid)) j
  have v := e.elim (Beacon.pull _ _ h).mp id
  exact Nat.le_trans b (Nat.le_of_not_gt (fun k => t.before k v h))

end Fixed50.Price

-- F50LoadingCost
namespace Fixed50.Price
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Physical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem lowerSignalVia {p z : Word} {i : Nat} {x : Tree}
    (e : orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x)
    (h : Beacon.On x) :
    13+(p.length+1)*(27016+10332*p.length+560*z.length) ≤ i := by
  rw [← formula]
  exact (earliestVia (lawForGrid:=lawForGrid)) (quiet (Fixed50.loading p z).1) e h

end Fixed50.Price

-- F50Evaluation
namespace Fixed50.Measured
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem criterionVia (f : Word →. Word) :
    Partrec f ↔ ∃ p, f=evaluate p := by
  constructor
  · intro h
    obtain ⟨p,g⟩ := ((Main.parityOnlyVia (lawForGrid:=lawForGrid)) f).mp h
    exact ⟨p,(sectionGraph p f).mp (fun x y => (g x y).trans (observes _ _).symm)⟩
  · rintro ⟨p,rfl⟩
    exact fileRec p

theorem actualVia (f : Word →. Word) :
    Partrec f ↔ ∃ p, ∀ x y, y ∈ f x ↔
      ∃ b t, Record (tree p x) b t ∧ Observable.run Observable.initial b=Character.output y := by
  change Partrec f ↔ ∃ p, ∀ x y, y ∈ f x ↔ Sees (tree p x) y
  rw [(criterionVia (lawForGrid:=lawForGrid))]
  exact exists_congr (fun p => (sectionGraph p f).symm)

end

end Fixed50.Measured

-- F50Whole
namespace Fixed50.Conclusion
variable (lawForGrid : _root_.Fixed50.Simulation.Laws)
include lawForGrid
open Bare Relay Free Physical
open Nat.Partrec (Code)
open Fixed50.Index (frame digits headWord letter encodeAt)
open Fixed50.Result (tree)
open Fixed50.Observable (Computes StreamGraph)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288
variable {n : Nat} {q : Fin n} {T : Tape.TM n} {d : Code}

theorem indexedVia (h : ∀ w, Candidate.SameSeed q T Index.interpreter w)
    {c : Code} {f : Word →. Word} {x : Word}
    (b : Computes (tree (file q (Blocks.twin T)) (frame c x)) f x) :
    Indexed q T c f x :=
  ⟨h _,b,(networkVia (lawForGrid:=lawForGrid)) _ _ _,rfl,Index.indexedFold _ _ _,Index.indexedSize _ _ _⟩

theorem exactIndexedVia (h : ∀ w, Candidate.SameSeed q T Index.interpreter w)
    (r : Transport.Interface (file q (Blocks.twin T)) d) (f : Word →. Word) :
    Partrec f ↔ ∃ c, ∀ x, Indexed q T c f x := by
  constructor
  · intro j
    obtain ⟨c,v⟩ := (r.binary f).mp j
    exact ⟨c,fun x => (indexedVia (lawForGrid:=lawForGrid)) h (v x)⟩
  · rintro ⟨c,v⟩
    exact (r.binary f).mpr ⟨c,fun x => (v x).computes⟩

theorem fixed50Via :
    (∀ w, seed w=outer (w.foldr bit Z) ∧
      SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
    Weak.Bounds ∧ Primrec₂ Candidate.compile ∧ Primrec₂ Candidate.inputCode ∧
    (∀ f : Word →. Word, Partrec f ↔ Candidate.Realizes f) ∧
    (∀ f : Word →. Word, Partrec f ↔ ∃ p, ∀ x y, y ∈ f x ↔ Measured.Sees (tree p x) y) ∧
    (∀ (n : Nat) (q : Fin n) (M : ROM.Machine n) (z : Word), Network q M z) ∧
    (∀ (p z : Word) (i : Nat) (x : Tree),
      (orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x) →
      Beacon.On x → 13+(p.length+1)*(27016+10332*p.length+560*z.length) ≤ i) ∧
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d u : Code),
      let p := file q (Blocks.twin T)
      Primrec₂ (encodeAt p) ∧ Transport.Interface p d ∧ Exchange.Bidirectional p u ∧
      (∀ c x, Indexed q T c (Index.applyCode c) x) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c, ∀ x, Indexed q T c f x) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x,
        StreamGraph (tree p (frame c x)) (fun y => y ∈ f x)) := by
  obtain ⟨v,e⟩ := Exchange.back
  obtain ⟨n,T,q,d,h,u,r⟩ := (Transport.fixedVia (lawForGrid:=lawForGrid))
  exact ⟨fun w => ⟨Physical.fold w,Physical.measures w⟩,
    Weak.limits,Candidate.compiler,Candidate.uniform,(Candidate.criterionVia (lawForGrid:=lawForGrid)),(Measured.actualVia (lawForGrid:=lawForGrid)),
    fun _ => (networkVia (lawForGrid:=lawForGrid)),fun _ _ _ _ e b => (Price.lowerSignalVia (lawForGrid:=lawForGrid)) e b,
    n,T,q,d,v,u,r,Exchange.assemble r.chosen.1 e,
    fun c x => (indexedVia (lawForGrid:=lawForGrid)) h (r.chosen.1 c x),(exactIndexedVia (lawForGrid:=lawForGrid)) h r,r.parity⟩

end

end Fixed50.Conclusion

#print axioms Fixed50.Result.tapeVia
#print axioms Fixed50.Recall.unpaddedVia
#print axioms Fixed50.Recall.lastVia
#print axioms Fixed50.Recall.recoverVia
#print axioms Fixed50.View.dimensionVia
#print axioms Fixed50.View.knowsVia
#print axioms Fixed50.View.rootVia
#print axioms Fixed50.View.headerVia
#print axioms Fixed50.View.computedVia
#print axioms Fixed50.View.equalVia
#print axioms Fixed50.View.totalVia
#print axioms Fixed50.View.materialVia
#print axioms Fixed50.View.monotoneVia
#print axioms Fixed50.Sites.canonicalVia
#print axioms Fixed50.Sites.increaseVia
#print axioms Fixed50.Journal.directVia
#print axioms Fixed50.Journal.retainedVia
#print axioms Fixed50.Journal.promotedVia
#print axioms Fixed50.Journal.containsVia
#print axioms Fixed50.Journal.realizedVia
#print axioms Fixed50.Journal.destinationVia
#print axioms Fixed50.Journal.extendVia
#print axioms Fixed50.Journal.togetherVia
#print axioms Fixed50.Screen.instanceOfVia
#print axioms Fixed50.Screen.renamedVia
#print axioms Fixed50.Screen.localLawVia
#print axioms Fixed50.Screen.activeVia
#print axioms Fixed50.Queries.exactWVia
#print axioms Fixed50.Window.queryVia
#print axioms Fixed50.Screen.pointVia
#print axioms Fixed50.Screen.alongVia
#print axioms Fixed50.Screen.fromSideVia
#print axioms Fixed50.Screen.initialRegionVia
#print axioms Fixed50.Screen.siteRegionVia
#print axioms Fixed50.Screen.boundVia
#print axioms Fixed50.Screen.local_head_budgetVia
#print axioms Fixed50.Screen.regularVia
#print axioms Fixed50.FrontierProof.laterVia
#print axioms Fixed50.FrontierProof.doorVia
#print axioms Fixed50.FrontierProof.guideVia
#print axioms Fixed50.FrontierProof.Wing.readyVia
#print axioms Fixed50.FrontierProof.Wing.editVia
#print axioms Fixed50.FrontierProof.Wing.stableVia
#print axioms Fixed50.FrontierProof.rootVia
#print axioms Fixed50.FrontierProof.Fixed.partsVia
#print axioms Fixed50.FrontierProof.arrangeVia
#print axioms Fixed50.FrontierProof.Wing.closedVia
#print axioms Fixed50.FrontierProof.Wing.primeVia
#print axioms Fixed50.FrontierProof.fixedStartVia
#print axioms Fixed50.FrontierProof.oneVia
#print axioms Fixed50.FrontierProof.parentsVia
#print axioms Fixed50.FrontierProof.branchesVia
#print axioms Fixed50.FrontierProof.prepareVia
#print axioms Fixed50.FrontierProof.readAtVia
#print axioms Fixed50.FrontierProof.localCubeVia
#print axioms Fixed50.FrontierProof.prepare_frontierVia
#print axioms Fixed50.FrontierProof.betweenVia
#print axioms Fixed50.FrontierProof.hypercubeVia
#print axioms Fixed50.FrontierProof.restingVia
#print axioms Fixed50.FrontierProof.realVia
#print axioms Fixed50.FrontierProof.singletonVia
#print axioms Fixed50.FrontierProof.orderedVia
#print axioms Fixed50.FrontierProof.finiteVia
#print axioms Fixed50.PhysicalUnion.exposeVia
#print axioms Fixed50.PhysicalUnion.routeDoorVia
#print axioms Fixed50.PhysicalUnion.routeNodeVia
#print axioms Fixed50.PhysicalUnion.routeRootVia
#print axioms Fixed50.PhysicalUnion.columnVia
#print axioms Fixed50.PhysicalUnion.From.preserveVia
#print axioms Fixed50.PhysicalUnion.From.columnsVia
#print axioms Fixed50.PhysicalUnion.From.arriveVia
#print axioms Fixed50.PhysicalUnion.From.endsVia
#print axioms Fixed50.PhysicalUnion.From.blockedVia
#print axioms Fixed50.PhysicalUnion.patchExistsVia
#print axioms Fixed50.PhysicalUnion.exposedVia
#print axioms Fixed50.PhysicalUnion.pairedVia
#print axioms Fixed50.PhysicalUnion.paidFreshVia
#print axioms Fixed50.PhysicalUnion.freshVia
#print axioms Fixed50.PhysicalUnion.initVia
#print axioms Fixed50.PhysicalUnion.agreeVia
#print axioms Fixed50.PhysicalUnion.primitiveVia
#print axioms Fixed50.PhysicalUnion.identifyVia
#print axioms Fixed50.PhysicalUnion.union_WVia
#print axioms Fixed50.PhysicalUnion.atomic_WVia
#print axioms Fixed50.PhysicalUnion.prefixPresentVia
#print axioms Fixed50.Projection.remainsVia
#print axioms Fixed50.Projection.equalAtVia
#print axioms Fixed50.Projection.changedVia
#print axioms Fixed50.Projection.rootKnownVia
#print axioms Fixed50.Projection.enabledParentVia
#print axioms Fixed50.Projection.singleVia
#print axioms Fixed50.Projection.Log.uniqueVia
#print axioms Fixed50.Projection.projectVia
#print axioms Fixed50.Projection.Log.scheduleVia
#print axioms Fixed50.Projection.divideVia
#print axioms Fixed50.Projection.Log.changesVia
#print axioms Fixed50.Projection.permutationVia
#print axioms Fixed50.Projection.costLogVia
#print axioms Fixed50.Projection.lowerVia
#print axioms Fixed50.Projection.languagesVia
#print axioms Fixed50.Projection.normalizeVia
#print axioms Fixed50.InnerProof.blindVia
#print axioms Fixed50.InnerProof.defeatsVia
#print axioms Fixed50.InnerProof.childVia
#print axioms Fixed50.InnerProof.contrastVia
#print axioms Fixed50.Projection.initialVia
#print axioms Fixed50.Projection.completeVia
#print axioms Fixed50.SectionProof.decideSideVia
#print axioms Fixed50.SectionProof.beginAtVia
#print axioms Fixed50.SectionProof.exposeVia
#print axioms Fixed50.SectionProof.localExistsVia
#print axioms Fixed50.SectionProof.goodVia
#print axioms Fixed50.SectionProof.laterPaidVia
#print axioms Fixed50.SectionProof.forwardVia
#print axioms Fixed50.SectionProof.immediateVia
#print axioms Fixed50.SectionProof.instantVia
#print axioms Fixed50.SectionProof.setupVia
#print axioms Fixed50.SectionProof.exactReadVia
#print axioms Fixed50.SectionProof.observedVia
#print axioms Fixed50.SectionProof.reflectOrderVia
#print axioms Fixed50.SectionProof.pinnedVia
#print axioms Fixed50.SectionProof.singleChangeVia
#print axioms Fixed50.SectionProof.prefix_sectionVia
#print axioms Fixed50.PhysicalUnion.physical_unionVia
#print axioms Fixed50.Waves.singleVia
#print axioms Fixed50.Waves.depthVia
#print axioms Fixed50.Waves.eventualVia
#print axioms Fixed50.Waves.separationVia
#print axioms Fixed50.Spatial.seenVia
#print axioms Fixed50.Spatial.deadlineVia
#print axioms Fixed50.Spatial.reachVia
#print axioms Fixed50.Main.togetherVia
#print axioms Fixed50.Main.forwardVia
#print axioms Fixed50.Main.parityOnlyVia
#print axioms Fixed50.Unified.observeVia
#print axioms Fixed50.Unified.everyTableVia
#print axioms Fixed50.Conclusion.aboveVia
#print axioms Fixed50.Conclusion.networkVia
#print axioms Fixed50.Observable.universalVia
#print axioms Fixed50.Candidate.criterionVia
#print axioms Fixed50.Index.oneTableVia
#print axioms Fixed50.Transport.fixedVia
#print axioms Fixed50.Price.actualPrefixVia
#print axioms Fixed50.Price.earliestVia
#print axioms Fixed50.Price.lowerSignalVia
#print axioms Fixed50.Measured.criterionVia
#print axioms Fixed50.Measured.actualVia
#print axioms Fixed50.Conclusion.indexedVia
#print axioms Fixed50.Conclusion.exactIndexedVia
#print axioms Fixed50.Conclusion.fixed50Via
