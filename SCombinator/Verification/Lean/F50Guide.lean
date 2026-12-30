import F50Tracked
import RelayFreshSide

/- A guide works from an arbitrary reduct. It accounts for the closed
   door itself as well as arms born after unrelated reductions. -/
namespace Fixed50.FrontierProof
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

def Wing (p : Fin n) (M : ROM.Machine n)
    (c : Tape.Cfg n) (i : Bool) (x : Tree) :=
  ∃ k, Next p M c i (Gate.arm i k,[]) ∧ Path (Gate.arm i k) x

def Young (p : Fin n) (M : ROM.Machine n)
    (c : Tape.Cfg n) (i : Bool) (x : Tree) :=
  Wing p M c i x ∧ spot p c x=none ∧ Later x

def Panel (p : Fin n) (M : ROM.Machine n)
    (c : Tape.Cfg n) (x : Tree) :=
  (∃ a b r, Mount x a b r ∧ Wing p M c false a ∧ Wing p M c true b) ∨
  (arms (Relay.Look.scan x).2=none ∧ ∃ y a b r, H x=some y ∧ Mount y a b r ∧
    Young p M c false a ∧ Young p M c true b)

def Guide (p : Fin n) (M : ROM.Machine n)
    (c : Tape.Cfg n) (x : Tree) :=
  ∀ y, Path x y → ¬ Clear y → Panel p M c y

theorem Guide.down (h : Guide p M c x) (q : Path x y) : Guide p M c y :=
  fun _ d => h _ (q.trans d)

theorem Guide.before (g : Guide p M c y) (k : Cut x y) : Guide p M c x :=
  fun z q e => g z (k z q e) e


theorem later (g : Next p M c i (x,[])) (h : Rim x y) : Later y := by
  have j : Develop (x,[]) y := ⟨y,[],rfl,h,.nil⟩
  unfold Next at g
  split at g
  · obtain ⟨_,f,k⟩ := g
    obtain ⟨z,e,q⟩ := f.trip.copy _ j
    have d := Fibre.finish (Journal.done k) q.path
    exact ⟨z,e,fun a => a.2 d.2.1,by rw [d.1];rfl⟩
  · obtain ⟨_,f,k⟩ := g
    obtain ⟨_,_,m,t,_⟩ := focus Result.verified k
    obtain ⟨z,e,q⟩ := (f.join m).trip.copy _ j
    have dr := t.closed q
    exact ⟨z,e,fun a => dr.1 a.1,dr.2⟩

theorem door (e : Door ids d (fun i => Gate.arm i u))
    (h : ∀ i, Next p M c i (Gate.arm i u,[])) :
    Guide p M c (atLevel d) := by
  intro x f _
  have j := Journal.productive false u
  rcases e.shape f with a|a
  · obtain ⟨b,w,r,k,m,i,z,y,v⟩ := e.expose a j
    exact .inr ⟨(e.read a).2.2,_,b,w,r,k,m,
      ⟨⟨u,h false,i.path⟩,SignalPath.noneYet y,later (h false) i⟩,
      ⟨⟨u,h true,z.path⟩,SignalPath.noneYet v,later (h true) z⟩⟩
  · obtain ⟨_,_,_,m,i,j,_⟩ := (e.full j).down a
    exact .inl ⟨_,_,_,m,⟨u,h false,i⟩,⟨u,h true,j⟩⟩

theorem guide (h : Point p M c ids d) : Guide p M c (atLevel d) := by
  obtain ⟨k,t,e,f,_,g⟩ := focus Result.verified h
  have r : Door ids t (fun i => Gate.arm i k) := f
  exact (door r g).before e.trip.strict

theorem Wing.ready (h : Wing p M c i x) (e : Path x y)
    (a : ¬ Clear y) : ∃ k, spot p c y=some k := by
  obtain ⟨_,h,j⟩ := h
  unfold Next at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    exact ⟨_,Fibre.stopped (Journal.done g) (f.trip.strict y (j.trans e) a)⟩
  · obtain ⟨t,f,g⟩ := h
    have d := (Journal.inspect (Screen.instanceOf p M []) ⟨t,g,rfl⟩
      (f.trip.strict y (j.trans e) a)).1
    exact ⟨_,SignalPath.edit d⟩

theorem Wing.edit (h : Wing p M c i x) (q : spot p c x=some (.inr c')) :
    Guide p M c' x ∧ ∀ z, Path x z → spot p c z=some (.inr c') := by
  obtain ⟨a,h,j⟩ := h
  unfold Next at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    cases (SignalPath.terminal f.trip.tour (Journal.done g) j q).1
  · obtain ⟨r,f,g⟩ := h
    obtain ⟨e,_,w⟩ := Journal.running (Screen.instanceOf p M []) f.trip.tour ⟨r,g,rfl⟩ j q
    cases e
    exact ⟨((guide g).before f.trip.strict).down j,w⟩

theorem Wing.stable {v : Look.Entry n} (h : Wing p M c i x) (q : spot p c x=some v) :
    ∀ z, Path x z → spot p c z=some v := by
  obtain ⟨a,h,j⟩ := h
  unfold Next at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    obtain ⟨rfl,w⟩ := SignalPath.terminal f.trip.tour (Journal.done g) j q
    exact w
  · obtain ⟨r,f,g⟩ := h
    obtain ⟨rfl,_,w⟩ := Journal.running (Screen.instanceOf p M []) f.trip.tour ⟨r,g,rfl⟩ j q
    exact w

variable {w : Word}
theorem mountExtra (m : Mount x a b r)
    (f : Rel (Screen.extra w) l) : Mount (chain x l) a b (r++l) := by
  refine ⟨?_,m.2.1,?_⟩
  · rw [m.1,duo,duo,Growth.cat]
  intro s d y z
  obtain ⟨_,_,rfl,i,k⟩ := SignalPath.strip d
  unfold duo
  rw [← Growth.cat,Screen.ignore (Cone.compose f k),Screen.ignore f]
  exact m.2.2 _ i _ _

theorem Panel.extra (h : Panel p M c x)
    (f : Rel (Screen.extra w) l) : Panel p M c (chain x l) := by
  rcases h with ⟨_,_,_,m,k⟩|⟨d,y,_,_,_,e,m,k⟩
  · exact .inl ⟨_,_,_,mountExtra m f,k⟩
  · exact .inr ⟨by rw [Screen.ignore f];exact d,
      _,_,_,_,(Growth.delta e l).1,mountExtra m f,k⟩

theorem Guide.pad (h : Guide p M c x) (e : Live x) :
    Guide p M c (chain x (Screen.extra w)) := by
  intro z f k
  obtain ⟨y,r,rfl,t,l⟩ := Fibre.separate e f
  have q : ¬ Clear y := fun d =>
    k ⟨by rw [Screen.ignore l];exact d.1,fun j => d.2 (Screen.offExtra l j)⟩
  exact (h _ t q).extra l

theorem root (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Guide p M (Contract.input p z) (atInput p M z) := by
  obtain ⟨_,_,cut,ten,g⟩ := Screen.beginAt (file p M) z
  have clear : 8∉[]++keep (preamble (file p M)) := by rw [filtered]; simp
  obtain ⟨t,h,r⟩ := Screen.logPath Result.verified (Screen.preambleSteps (launch p M z)) g clear
  rw [filtered] at h r
  have d : Point p M (Contract.input p z) [50] t := ⟨_,Cycle.init p M [] z,r⟩
  have k := ((guide d).before h.trip.strict).before cut
  have live := ((Screen.point d).before h.trip).region.live.up (Free.path ten)
  exact (k.pad (w:=channel (file p M) z) live).before (Screen.beforeBoot _)

#print axioms Fixed50.FrontierProof.Guide.down
#print axioms Fixed50.FrontierProof.Guide.before
#print axioms Fixed50.FrontierProof.later
#print axioms Fixed50.FrontierProof.door
#print axioms Fixed50.FrontierProof.guide
#print axioms Fixed50.FrontierProof.Wing.ready
#print axioms Fixed50.FrontierProof.Wing.edit
#print axioms Fixed50.FrontierProof.Wing.stable
#print axioms Fixed50.FrontierProof.mountExtra
#print axioms Fixed50.FrontierProof.Panel.extra
#print axioms Fixed50.FrontierProof.Guide.pad
#print axioms Fixed50.FrontierProof.root
end Fixed50.FrontierProof
