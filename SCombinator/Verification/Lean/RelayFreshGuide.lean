import RelayFreshLater

/- The next exposed pair is identified at every possible end of local
   search. Retain the origin of each arm and the absence of a stale spot. -/
namespace Relay.Fresh
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms spot)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r : List Tree}
open Early (Clear Later Mount Promise Patch Seek Child)

def Wing (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits)
    (c : Tape.Cfg n) (i : Bool) (x : Tree) :=
  ∃ a, Arm v p M u c i (a,[]) ∧ Path a x

def Young (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits)
    (c : Tape.Cfg n) (i : Bool) (x : Tree) :=
  Wing v p M u c i x ∧ spot p c x=none ∧ Later x

def Panel (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits)
    (c : Tape.Cfg n) (x : Tree) :=
  (∃ a b r, Mount x a b r ∧ Wing v p M u c false a ∧ Wing v p M u c true b) ∨
  (arms (scan x).2=none ∧ ∃ y a b r, H x=some y ∧ Mount y a b r ∧
    Young v p M u c false a ∧ Young v p M u c true b)

def Guide (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits)
    (c : Tape.Cfg n) (x : Tree) :=
  ∀ y, Path x y → ¬ Clear y → Panel v p M u c y

theorem Guide.down (h : Guide v p M u c x) (q : Path x y) : Guide v p M u c y :=
  fun _ d => h _ (q.trans d)

theorem Guide.before (g : Guide v p M u c y) (k : Cut x y) : Guide v p M u c x :=
  fun z q e => g z (k z q e) e

theorem Door.guide (law : Laws v) (e : Door ids t br) (h : Children v p M u c br) :
    Guide v p M u c (atLevel t) := by
  intro x f _
  have j := (h false).live law
  rcases e.shape f with a|a
  · obtain ⟨b,d,r,k,m,i,z,y,w⟩ := e.expose a j
    exact .inr ⟨(e.read a).2.2,_,b,d,r,k,m,
      ⟨⟨_,h false,i.path⟩,SignalPath.noneYet y,(h false).later law i⟩,
      ⟨⟨_,h true,z.path⟩,SignalPath.noneYet w,(h true).later law z⟩⟩
  · obtain ⟨_,_,_,m,i,j,_⟩ := (e.full j).down a
    exact .inl ⟨_,_,_,m,⟨_,h false,i⟩,⟨_,h true,j⟩⟩

theorem Node.guide (law : Laws v) (h : Node v p M u c ids t) :
    Guide v p M u c (atLevel t) := by
  obtain ⟨_,_,e,f,g⟩ := focus law h
  exact (f.guide law g).before e.strict

theorem Wing.ready (law : Laws v) (h : Wing v p M u c i x) (e : Path x y)
    (a : ¬ Clear y) : ∃ k, spot p c y=some k := by
  obtain ⟨_,h,j⟩ := h
  unfold Arm at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    exact ⟨_,Fibre.stopped g (f.strict y (j.trans e) a)⟩
  · obtain ⟨_,f,g⟩ := h
    have d := (SignalPath.inspect law g.old (f.strict y (j.trans e) a)).1
    exact ⟨_,SignalPath.edit d⟩

theorem Wing.edit {b : Tape.Cfg n} (law : Laws v) (h : Wing v p M u c i x)
    (q : spot p c x=some (.inr b)) :
    Guide v p M u b x ∧ ∀ z, Path x z → spot p c z=some (.inr b) := by
  obtain ⟨a,h,j⟩ := h
  unfold Arm at h
  split at h
  · obtain ⟨_,f,g⟩ := h
    cases (SignalPath.terminal f.tour g j q).1
  · obtain ⟨_,f,g⟩ := h
    obtain ⟨e,_,w⟩ := SignalPath.running law f.tour g.old j q
    cases e
    exact ⟨((g.guide law).before f.strict).down j,w⟩

#print axioms Relay.Fresh.Door.guide
#print axioms Relay.Fresh.Node.guide
#print axioms Relay.Fresh.Wing.ready
#print axioms Relay.Fresh.Wing.edit
end Relay.Fresh
