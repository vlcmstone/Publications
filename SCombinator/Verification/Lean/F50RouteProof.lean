import F50Paid

/- A guide retaining the three input fields of a waiting split. It
   supplies the missing occurrence information in an arbitrary side. -/
namespace Fixed50.PhysicalUnion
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

def SplitAt (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n) (x : Tree) :=
  ∃ a b l, Mount x a b l ∧ Wing p M c false a ∧ Wing p M c true b

def Route (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n) (x : Tree) :=
  ∀ y, Path x y → ¬ Clear y → SplitAt p M c y ∨ Shut p M c y

theorem Route.down (g : Route p M c x) (q : Path x y) : Route p M c y :=
  fun _ d => g _ (q.trans d)

theorem Route.before (g : Route p M c y) (k : Cut x y) : Route p M c x :=
  fun z q e => g z (k z q e) e

theorem expose (e : Door ids d (fun i => Gate.arm i u))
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
    ⟨⟨u,h false,one.path⟩,SignalPath.noneYet (silent _ _ one),later (h false) one⟩,
    ⟨⟨u,h true,two.path⟩,SignalPath.noneYet (silent _ _ two),later (h true) two⟩⟩
  intro l t x y
  rw [Fibre.held n k o (Cone.compose z t),Fibre.held n k o z]

theorem routeDoor (e : Door ids d (fun i => Gate.arm i u))
    (h : ∀ i, Next p M c i (Gate.arm i u,[])) :
    Route p M c (atLevel d) := by
  intro x f _
  rcases e.shape f with a|a
  · exact .inr (expose e h a)
  · obtain ⟨_,_,_,m,i,j,_⟩ := (e.full (Journal.productive false u)).down a
    exact .inl ⟨_,_,_,m,⟨u,h false,i⟩,⟨u,h true,j⟩⟩

theorem routeNode (h : Point p M c ids d) : Route p M c (atLevel d) := by
  obtain ⟨k,t,e,f,_,g⟩ := focus Result.verified h
  have r : Door ids t (fun i => Gate.arm i k) := f
  exact (routeDoor r g).before e.trip.strict

theorem Shut.pad (h : Shut p M c x) (f : Rel (Screen.extra w) l) :
    Shut p M c (chain x l) := by
  obtain ⟨b,g,a,r,rfl,j,t⟩ := h
  have m := mountExtra j f
  rw [Growth.cat]
  refine ⟨b,g,a,r++l,rfl,?_,t⟩
  unfold duo at m ⊢
  rw [Growth.cat] at m
  exact m

theorem Route.pad (h : Route p M c x) (e : Live x) :
    Route p M c (chain x (Screen.extra w)) := by
  intro z f k
  obtain ⟨y,r,rfl,t,l⟩ := Fibre.separate e f
  have q : ¬ Clear y := fun d =>
    k ⟨by rw [Screen.ignore l];exact d.1,fun j => d.2 (Screen.offExtra l j)⟩
  rcases h _ t q with ⟨_,_,_,m,g⟩|r
  · exact .inl ⟨_,_,_,mountExtra m l,g⟩
  · exact .inr (r.pad l)

theorem routeRoot (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Route p M (Contract.input p z) (atInput p M z) := by
  obtain ⟨_,_,cut,ten,g⟩ := Screen.beginAt (file p M) z
  have clear : 8∉[]++keep (preamble (file p M)) := by rw [filtered]; simp
  obtain ⟨t,h,r⟩ := Screen.logPath Result.verified (Screen.preambleSteps (launch p M z)) g clear
  rw [filtered] at h r
  have d : Point p M (Contract.input p z) [50] t := ⟨_,Cycle.init p M [] z,r⟩
  have k := ((routeNode d).before h.trip.strict).before cut
  have live := ((Screen.point d).before h.trip).region.live.up (Free.path ten)
  exact (k.pad (w:=channel (file p M) z) live).before (Screen.beforeBoot _)

#print axioms Fixed50.PhysicalUnion.Route.down
#print axioms Fixed50.PhysicalUnion.Route.before
#print axioms Fixed50.PhysicalUnion.expose
#print axioms Fixed50.PhysicalUnion.routeDoor
#print axioms Fixed50.PhysicalUnion.routeNode
#print axioms Fixed50.PhysicalUnion.Shut.pad
#print axioms Fixed50.PhysicalUnion.Route.pad
#print axioms Fixed50.PhysicalUnion.routeRoot
end Fixed50.PhysicalUnion
