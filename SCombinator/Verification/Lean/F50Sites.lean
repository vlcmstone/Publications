import F50Backwards
import F50View

/- A site is either an arbitrary reduct of the seed or a side exposed
   during the first search at a site. No command, phase, or caller's
   version number occurs in this definition. -/
namespace Fixed50.Sites
open Bare Bare.Tree Relay Free Physical
open Relay.Early (Seek Mount Good Patch)
open Relay.Look (arms scan)
open Fixed50.Backwards (Kept)
open Growth (leaves)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {B x y a b t : Tree} {r : List Tree}
  {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}

inductive At (B : Tree) : Tree → Prop where
  | start {x : Tree} : Path B x → At B x
  | arm {x y a b : Tree} : At B x → Seek x y → arms (Relay.Look.scan y).2=some (a,b) →
      (i : Bool) → At B (bif i then b else a)

structure Local (B : Tree) : Prop where
  search : ∀ {x}, At B x → Good x
  pair : ∀ {x y a b}, At B x → Seek x y → arms (Relay.Look.scan y).2=some (a,b) →
    ∃ r, Mount y a b r

theorem inside (h : Mount x a b r) (g : Kept x) : Kept a ∧ Kept b := by
  rw [h.1] at g
  have under : ∀ {y : Tree} {l : List Tree}, Kept (Contract.chain y l) → Kept y := by
    intro y l
    induction l generalizing y with
    | nil => exact id
    | cons t l ih => exact fun g => (ih (y:=app y t) g).left
  have k := under (y:=app a b) (l:=r) g
  exact ⟨k.left,k.right⟩

theorem smaller (law : Local B) (d : At B x) (h : Kept x) (s : Seek x y)
    (j : arms (Relay.Look.scan y).2=some (a,b)) :
    ∃ r, Mount y a b r ∧
    (At B a ∧ Kept a ∧ leaves a < leaves x) ∧
    (At B b ∧ Kept b ∧ leaves b < leaves x) := by
  obtain ⟨r,m⟩ := law.pair d s j
  obtain ⟨l,u⟩ := inside m (h.down s.path)
  obtain ⟨f,g⟩ := Backwards.shrink s h j
  exact ⟨r,m,⟨.arm d s j false,l,f⟩,⟨.arm d s j true,u,g⟩⟩

theorem construct (law : Local B) (d : At B x) (h : Kept x) :
    ∃ y, Patch x y := by
  suffices ∀ (k : Nat) (x : Tree), leaves x < k → At B x → Kept x →
      ∃ y, Patch x y from this _ x (Nat.lt_succ_self _) d h
  intro k
  induction k with
  | zero => intro x t;contradiction
  | succ k ih =>
    intro x len f h
    have g := law.search f
    obtain ⟨y,s⟩ := (g _ (.nil _)).1
    cases t : arms (Relay.Look.scan y).2 with
    | none => exact ⟨_,.still s t⟩
    | some z =>
      obtain ⟨a,b⟩ := z
      obtain ⟨r,m,⟨u,l,e⟩,v,j,p⟩ := smaller law f h s t
      obtain ⟨_,i⟩ := ih a (by omega) u l
      obtain ⟨_,z⟩ := ih b (by omega) v j
      exact ⟨_,.split g s m i z⟩

theorem materialize {w : Word} (law : Local (seed w)) (h : Path (seed w) x) :
    ∃! y, Patch x y := by
  obtain ⟨_,f⟩ := construct law (.start h) (Backwards.start w h)
  exact ⟨_,f,fun _ e => e.unique f⟩

theorem canonical (law : Local (atInput q M z)) (h : Path (atInput q M z) x) :
    ∃ y, Patch x y ∧ Path x y ∧ View.W n x=View.V n y ∧
      View.W n y=View.W n x ∧
      (∀ t, Patch x t → t=y) ∧
      (∃ k, ∀ m ≥ k, ∀ s, View.poll n m x s=some (View.W n x s)) := by
  obtain ⟨y,f,j⟩ := materialize (w:=channel (file q M) z) law h
  exact ⟨y,f,f.path,View.equal h f,(View.material h f).2.2,j,(View.total h f).1⟩

theorem increase (law : Local (atInput q M z)) (h : Path (atInput q M z) x)
    (e : Path x y)
    (mon : ∀ a b, Path (atInput q M z) a → Path a b → View.Includes (View.V n a) (View.V n b)) :
    View.Includes (View.W n x) (View.W n y) := by
  obtain ⟨_,p,_⟩ := canonical law h
  obtain ⟨_,r,_⟩ := canonical law (h.trans e)
  exact View.monotone h e p r mon

#print axioms Fixed50.Sites.inside
#print axioms Fixed50.Sites.smaller
#print axioms Fixed50.Sites.construct
#print axioms Fixed50.Sites.materialize
#print axioms Fixed50.Sites.canonical
#print axioms Fixed50.Sites.increase
end Fixed50.Sites
