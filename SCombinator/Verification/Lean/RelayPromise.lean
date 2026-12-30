import RelayOriginal
import RelayEarlyFork

/- Entire free cones are admitted, not just canonical heads. The
   external fields may change independently on the two sides. -/
namespace Relay.Early
open Bare Bare.Tree Free
open Look (scan arms)
open Contract (chain)
open Service (duo Laws extra)
open Fibre (Live)
open Blocks (Version)
open SignalPath (Node)
open Search (Bits)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {v : Version} {x y z a b d t : Tree} {r l k : List Tree}
  {n : Nat} {p : Fin n} {M : ROM.Machine n} {i : Bool} {c : Tape.Cfg n}
  {u w : Bits} {ids js : List Nat} {P : Tree → Prop}

def Mount (x a b : Tree) (r : List Tree) :=
  x=duo a b r ∧ Live a ∧
  ∀ s, Rel r s → ∀ f g, scan (duo f g s)=((scan x).1,some (app f g))

theorem Mount.read (m : Mount x a b r) : arms (scan x).2=some (a,b) := by
  obtain ⟨rfl,h,k⟩ := m
  have t := congrArg Prod.snd (k r (same _) a b)
  simp [t,arms,h.wide]

theorem Mount.inside (m : Mount x a b r) (g : Kept v x) : Kept v a ∧ Kept v b := by
  rw [m.1] at g
  have under : ∀ {y : Tree} {l : List Tree}, Kept v (chain y l) → Kept v y := by
    intro y l
    induction l generalizing y with
    | nil => exact id
    | cons t l ih => exact fun g => (ih (y:=app y t) g).left
  have j := under (y:=app a b) (l:=r) g
  exact ⟨j.left,j.right⟩

theorem Mount.down (m : Mount x a b r) (f : Path x y) :
    ∃ d e s, Mount y d e s ∧ Path a d ∧ Path b e ∧ Rel r s := by
  obtain ⟨rfl,h,k⟩ := m
  obtain ⟨d,e,s,rfl,i,j,l⟩ := Fibre.pair h f
  refine ⟨_,_,_,⟨rfl,h.down i,?_⟩,i,j,l⟩
  intro t u a' b'
  rw [k _ (Cone.compose l u),k _ l]

theorem Mount.stays (m : Mount x a b r) : ∀ y, Path x y → Opened y := by
  intro y f
  obtain ⟨_,_,_,j,_⟩ := m.down f
  exact ⟨_,_,j.read⟩

def Promise (P : Tree → Prop) (x : Tree) :=
  Good x ∧ ∀ y, Path x y → ∀ a b, arms (scan y).2=some (a,b) →
    ∃ r, Mount y a b r ∧ P a ∧ P b

theorem Promise.down (g : Promise P x) (h : Path x y) : Promise P y :=
  ⟨g.1.down h,fun _ e => g.2 _ (h.trans e)⟩

theorem Promise.before (h : H x=some y) (u : Uniform x) (g : Promise P y) : Promise P x := by
  refine ⟨Early.before h u g.1,?_⟩
  intro t f a b s
  rcases Cone.splitPath f with r|⟨_,i,d⟩
  · rcases u with o|o
    · rw [o _ r] at s;contradiction
    · obtain ⟨_,_,_,e⟩ := o _ r
      rw [e] at s;contradiction
  · rw [h] at i;cases i;exact g.2 _ d _ _ s

theorem Tour.promise (e : Tour ids js x y) (g : Promise P y) : Promise P x := by
  induction e with
  | nil => exact g
  | go h _ f _ ih => exact Promise.before h f.uniform (ih g)

def Child (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (x : Tree) :=
  ∃ (c : Tape.Cfg n) (i : Bool) (a : Tree), Arm v p M u c i a ∧ Path a x

theorem Arm.old (g : Arm v p M u c i x) : SignalPath.Arm v p M u c i x := by
  unfold Arm at g
  unfold SignalPath.Arm
  cases t : M i c.q c.a with
  | none => rw [t] at g; obtain ⟨_,h,k⟩ := g;exact ⟨_,h.old,k⟩
  | some e =>
    obtain ⟨_,_,_⟩ := e
    rw [t] at g
    obtain ⟨_,h,k⟩ := g
    exact ⟨_,h.old,k⟩

theorem steady (law : Laws v) (g : Node v p M u c ids x) :
    Promise (Child v p M u) x := by
  obtain ⟨br,r,f,o,s,t⟩ := focus law g
  have m : Mount (duo (br false) (br true) r) (br false) (br true) r := by
    refine ⟨rfl,SignalPath.armLive law (t false).old,?_⟩
    intro l d a b
    rw [Fibre.held (SignalPath.noEight g) s o d,Look.fork s (SignalPath.noEight g)]
  apply f.1.promise
  refine ⟨allReady (fun _ h => .inr (.inl (m.stays _ h))),?_⟩
  intro y h a b e
  obtain ⟨d,j,l,k,i,q,_⟩ := m.down h
  rw [k.read] at e
  cases e
  exact ⟨_,k,⟨c,false,_,t false,i⟩,c,true,_,t true,q⟩

theorem next (law : Laws v) (g : Child v p M u x) : Promise (Child v p M u) x := by
  obtain ⟨c,i,a,h,f⟩ := g
  apply Promise.down _ f
  unfold Arm at h
  split at h
  · obtain ⟨_,t,k⟩ := h
    apply t.promise
    refine ⟨allReady ?_,?_⟩
    · intro y d
      obtain ⟨j,o,_⟩ := Fibre.finish k d
      exact .inr (.inr ⟨congrArg Prod.snd j,o⟩)
    · intro y d a b e
      rw [(Fibre.finish k d).1] at e;contradiction
  · obtain ⟨_,t,k⟩ := h
    exact t.promise (steady law k)

#print axioms Relay.Early.Mount.inside
#print axioms Relay.Early.Mount.down
#print axioms Relay.Early.Mount.stays
#print axioms Relay.Early.Promise.before
#print axioms Relay.Early.steady
#print axioms Relay.Early.next
end Relay.Early
