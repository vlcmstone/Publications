import F50Guide

/- A first visible transition is chosen on the local head path while
   no pair of children is visible, even to the eager reader. -/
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
open Relay.Fresh (form blocked side atSide atZero)

/- The two names describe the reader only. Both the preparation of a
   frontier and the analysis of a disjoint family need this signature. -/
abbrev MapAt (n : Nat) := Word → Option (Label n)
def direct (p : Fin n) (c : Tape.Cfg n) (x : Tree) : MapAt n := fun s => walk p s c x

def Children (p : Fin n) (M : ROM.Machine n) :=
  Journal.Child (Screen.node p M) p M
def Fixed (p : Fin n) (M : ROM.Machine n) (x : Tree) :=
  Promise (Children p M) x ∧ Patch x x

theorem Fixed.build (q : Promise (Children p M) x) (m : Mount x a b r)
    (f : Patch a a) (g : Patch b b) : Fixed p M x := by
  refine ⟨q,?_⟩
  have t := Patch.split q.1 (.stop (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩)))) m f g
  exact m.1.symm ▸ t

theorem Fixed.parts (q : Promise (Children p M) x) (m : Mount x a b r) :
    Promise (Children p M) a ∧ Promise (Children p M) b := by
  obtain ⟨_,_,g,j⟩ := q.2 _ (.nil _) _ _ m.read
  exact ⟨Journal.next (Screen.instanceOf p M []) g,Journal.next (Screen.instanceOf p M []) j⟩

def Pair (p : Fin n) (M : ROM.Machine n) (c : Tape.Cfg n)
    (x a b : Tree) (r : List Tree) :=
  Mount x a b r ∧ Promise (Children p M) x ∧
  Wing p M c false a ∧ Wing p M c true b ∧
  Fixed p M a ∧ Fixed p M b

theorem arrange (h : Guide p M c x) (q : Fixed p M x) :
    ∃ y a b r, Path x y ∧ (∀ s, walk p s c x=walk p s c y) ∧ Pair p M c y a b r := by
  rcases form q.2 with ⟨y,f,k⟩|⟨a,b,r,m,i,j⟩
  · rcases h _ f.path f.last with ⟨_,_,_,m,_⟩|⟨_,z,a,b,r,e,m,d,t⟩
    · rw [m.read] at k;contradiction
    have w := f.path.trans (.more (headStep e) (.nil _))
    have s := q.1.down w
    obtain ⟨l,r'⟩ := Fixed.parts s m
    refine ⟨z,a,b,r,w,?_,m,s,d.1,t.1,⟨l,d.2.2.still l⟩,⟨r',t.2.2.still r'⟩⟩
    intro u
    cases u with
    | nil => rfl
    | cons bit l =>
      cases bit <;> simp [walk,blocked f k,m.read,d.2.1,t.2.1]
  · rcases h _ (.nil _) (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩))) with
      ⟨_,_,_,k,d,t⟩|⟨w,_⟩
    · cases k.read.symm.trans m.read
      obtain ⟨l,r'⟩ := Fixed.parts q.1 m
      exact ⟨_,_,_,_,.nil _,fun _ => rfl,m,q.1,d,t,⟨l,i⟩,⟨r',j⟩⟩
    · rw [m.read] at w;contradiction


theorem Wing.down (g : Wing p M c i x) (h : Path x y) : Wing p M c i y := by
  obtain ⟨_,f,k⟩ := g
  exact ⟨_,f,k.trans h⟩

theorem Wing.closed (g : Wing p M c i x) (q : Fixed p M x) (off : spot p c x=none) :
    ∃ t, Seek x t ∧ arms (Relay.Look.scan t).2=none ∧ ∃ e, spot p c t=some e := by
  rcases form q.2 with ⟨y,f,k⟩|⟨_,_,_,m,_⟩
  · exact ⟨y,f,k,g.ready f.path f.last⟩
  · obtain ⟨_,a⟩ := g.ready (.nil _) (Early.Ready.stop (.inr (.inl ⟨_,_,m.read⟩)))
    rw [off] at a
    contradiction

theorem predecessor {v : Look.Entry n} (e : Seek x t) (j : spot p c t=some v)
    (d : spot p c x=none) :
    ∃ a b z, Path x a ∧ H a=some b ∧ Seek a t ∧ Seek b t ∧ spot p c a=none ∧
      spot p c b=some z := by
  induction e with
  | stop => rw [d] at j;contradiction
  | @more x y t clear h f ih =>
    cases b : spot p c y with
    | none =>
      obtain ⟨a,u,w,k,q⟩ := ih j b
      exact ⟨a,u,w,.more (headStep h) k,q⟩
    | some w => exact ⟨x,y,w,.nil _,h,.more clear h f,f,d,b⟩

theorem Wing.prime (g : Wing p M c i x) (q : Fixed p M x) (off : spot p c x=none) :
    ∃ a b v, Path x a ∧ H a=some b ∧ (¬Path b a) ∧
      Fixed p M a ∧ Fixed p M b ∧ spot p c a=none ∧ spot p c b=some v ∧
      arms (Relay.Look.scan b).2=none := by
  obtain ⟨_,f,h,_,j⟩ := g.closed q off
  obtain ⟨a,b,v,k,r,s,t,d,w⟩ := predecessor f j off
  have u := k.trans (.more (headStep r) (.nil _))
  refine ⟨a,b,v,k,r,?_,⟨q.1.down k,.still s h⟩,⟨q.1.down u,.still t h⟩,
    d,w,Early.idle t h⟩
  intro l
  have e := (g.down u).stable w _ l
  rw [d] at e
  contradiction

theorem fixedStart (p : Fin n) (M : ROM.Machine n) (w : Word) (h : Path (atInput p M w) x)
    (f : Patch x x) : Fixed p M x :=
  ⟨Journal.site (Screen.instanceOf p M w) (.start h),f⟩

#print axioms Fixed50.FrontierProof.Fixed.build
#print axioms Fixed50.FrontierProof.Fixed.parts
#print axioms Fixed50.FrontierProof.arrange
#print axioms Fixed50.FrontierProof.Wing.down
#print axioms Fixed50.FrontierProof.Wing.closed
#print axioms Fixed50.FrontierProof.predecessor
#print axioms Fixed50.FrontierProof.Wing.prime
#print axioms Fixed50.FrontierProof.fixedStart
end Fixed50.FrontierProof
