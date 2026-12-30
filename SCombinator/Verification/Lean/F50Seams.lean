import F50Positions

/- Use the existence and uniqueness of the materialization as an
   interface. The observers used on arms are the actual local readers. -/
namespace Fixed50.PhysicalUnion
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

structure Valid (p : Fin n) (M : ROM.Machine n) (k : Place n) (x : Tree) : Prop where
  kept : Kept x
  promise : Promise (Children p M) x
  source : From p M k x

theorem Valid.down (g : Valid p M k x) (q : Path x y) : Valid p M k y :=
  ⟨g.kept.down q,g.promise.down q,g.source.down q⟩

theorem patchExists (g : Promise (Children p M) x) (f : Kept x) : ∃ t, Patch x t := by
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
      have law := Screen.instanceOf p M []
      obtain ⟨_,l⟩ := ih a (by omega) (Journal.next law u) q
      obtain ⟨_,r⟩ := ih b (by omega) (Journal.next law v) d
      exact ⟨_,.split g.1 e j l r⟩

def Present (p : Fin n) (k : Place n) (x : Tree) (s : Word) :=
  ∃ t, Patch x t ∧ ∃ e, k.read p t s=some e

theorem material (h : Patch x y) : Present p k x s ↔ ∃ e, k.read p y s=some e := by
  constructor
  · rintro ⟨_,f,g⟩
    rw [h.unique f]
    exact g
  · exact fun g => ⟨_,h,g⟩

theorem exposed (v : Valid p M k x) (e : Seek x y) (t : arms (Relay.Look.scan y).2=some (a,b)) :
    Aligned p M k y ∧
    (∃ l, Mount y a b l) ∧ Valid p M (k.child M false) a ∧ Valid p M (k.child M true) b := by
  have o : Opened y := ⟨a,b,t⟩
  rcases v.source.arrive e with h|⟨d,⟨f,g,l,m,u,w⟩|r⟩
  · exact ((h _ (.nil _)).2 o).elim
  · cases m.read.symm.trans t
    obtain ⟨j,q⟩ := Sites.inside m (v.kept.down e.path)
    obtain ⟨sa,sb⟩ := FrontierProof.Fixed.parts (v.promise.down e.path) m
    exact ⟨d,⟨_,m⟩,⟨j,sa,u⟩,⟨q,sb,w⟩⟩
  · exact (r.unpaid o).elim

theorem sameSuffix (m : Mount y a b l) (d : y=chain (app a b) r) : l=r := by
  have t := congrArg (fun z => args z []) (m.1.symm.trans d)
  have f (s : List Tree) : args (chain (app a b) s) [] = args (app a b) [] ++ s := by
    rw [Forest.col,← BinaryShell.argCat,List.nil_append]
  unfold duo at t
  rw [f,f] at t
  exact List.append_cancel_left t

theorem adjust (m : Mount y a b l) (q : Path a u) (w : Path b v) (d : Rel l r) :
    Mount (duo u v r) u v r ∧ Path y (duo u v r) := by
  have a := (m.change q w).1
  refine ⟨stableMount a d,?_⟩
  rw [m.1]
  exact under (q.pair w) d

theorem pairRead (g : Good t) (h : Seek t y) (j : Mount y a b l)
    (u : Aligned p M k y) (pa : Patch a x) (pb : Patch b v) :
    Present p k t [] ∧
    (∀ s, Present p k t (false::s) ↔ Present p (k.child M false) a s) ∧
    (∀ s, Present p k t (true::s) ↔ Present p (k.child M true) b s) := by
  have patch := Patch.split g h j pa pb
  obtain ⟨m,q⟩ := j.change pa.path pb.path
  refine ⟨(material patch).mpr ?_,?_,?_⟩
  · rw [u _ q]
    exact ⟨_,rfl⟩
  · intro s
    rw [material patch,material pa,u _ q]
    unfold direct
    rw [atSide m]
    rfl
  · intro s
    rw [material patch,material pb,u _ q]
    unfold direct
    rw [atSide m]
    rfl

theorem paired (g : Valid p M k x) (e : Seek x y) (j : arms (Relay.Look.scan y).2=some (a,b))
    (d : y=chain (app a b) l) (q : Path x t) (w : Path a u) (f : Path b v)
    (h : Rel l r) (s : Seek t (chain (app u v) r)) :
    Present p k t [] ∧
    (∀ z, Present p k t (false::z) ↔ Present p (k.child M false) u z) ∧
    (∀ z, Present p k t (true::z) ↔ Present p (k.child M true) v z) := by
  obtain ⟨tag,⟨i,m⟩,a',b'⟩ := exposed g e j
  have h' := sameSuffix m d
  subst i
  obtain ⟨u',t'⟩ := adjust m w f h
  obtain ⟨_,l⟩ := patchExists (a'.promise.down w) (a'.kept.down w)
  obtain ⟨_,r⟩ := patchExists (b'.promise.down f) (b'.kept.down f)
  exact pairRead (g.promise.1.down q) s u' (fun _ z => tag _ (t'.trans z)) l r

#print axioms Fixed50.PhysicalUnion.Valid.down
#print axioms Fixed50.PhysicalUnion.patchExists
#print axioms Fixed50.PhysicalUnion.material
#print axioms Fixed50.PhysicalUnion.exposed
#print axioms Fixed50.PhysicalUnion.sameSuffix
#print axioms Fixed50.PhysicalUnion.adjust
#print axioms Fixed50.PhysicalUnion.pairRead
#print axioms Fixed50.PhysicalUnion.paired
end Fixed50.PhysicalUnion
