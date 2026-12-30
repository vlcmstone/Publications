import RelayEarlyStart

/- A witness records exactly which copies the reader keeps. A failed
   lookahead leaves its input untouched, even if its copy advanced. -/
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

open Growth (leaves)

theorem Mount.only (e : Mount x a b r) (g : Mount x a b l) : r=l := by
  have t := congrArg (fun z => args z []) (e.1.symm.trans g.1)
  have f (s : List Tree) : args (duo a b s) [] = args (app a b) [] ++ s := by
    rw [duo,Forest.col,← BinaryShell.argCat,List.nil_append]
  rw [f,f] at t
  exact List.append_cancel_left t

theorem Mount.change (m : Mount x a b r) (h : Path a d) (j : Path b t) :
    Mount (duo d t r) d t r ∧ Path x (duo d t r) := by
  refine ⟨⟨rfl,m.2.1.down h,?_⟩,?_⟩
  · intro l o f g
    rw [m.2.2 _ o,m.2.2 _ (same r)]
  · rw [m.1]
    exact under (h.pair j) (same _)

theorem Mount.compare (m : Mount x a b r) (q : Mount y d t l)
    (h : Path x y) :
    Path a d ∧ Path b t ∧ Rel r l := by
  obtain ⟨_,_,_,k,i,j,u⟩ := m.down h
  have eq := k.read.symm.trans q.read
  cases eq
  rw [← k.only q]
  exact ⟨i,j,u⟩

inductive Patch : Tree → Tree → Prop where
  | still {x y : Tree} : Seek x y → arms (scan y).2=none → Patch x x
  | split {x y a b d t : Tree} {r : List Tree} :
      Good x → Seek x y → Mount y a b r →
      Patch a d → Patch b t → Patch x (duo d t r)

theorem Patch.path (h : Patch x y) : Path x y := by
  induction h with
  | still => exact .nil _
  | split _ s m _ _ i j => exact s.path.trans (m.change i j).2

theorem Patch.existsFrom (law : Laws v) (g : Promise (Child v p M u) x) (h : Kept v x) :
    ∃ y, Patch x y := by
  suffices ∀ (k : Nat) (x : Tree), leaves x < k → Promise (Child v p M u) x →
      Kept v x → ∃ y, Patch x y from this _ x (Nat.lt_succ_self _) g h
  intro k
  induction k with
  | zero => intro x t;contradiction
  | succ k ih =>
    intro x len g h
    obtain ⟨y,s⟩ := (g.1 _ (.nil _)).1
    cases t : arms (scan y).2 with
    | none => exact ⟨_,.still s t⟩
    | some z =>
      obtain ⟨a,b⟩ := z
      obtain ⟨r,m,f,j⟩ := g.2 y s.path _ _ t
      obtain ⟨l,r'⟩ := m.inside (h.down s.path)
      obtain ⟨q,d⟩ := s.shrink h t
      obtain ⟨_,i⟩ := ih a (by omega) (next law f) l
      obtain ⟨_,z⟩ := ih b (by omega) (next law j) r'
      exact ⟨_,.split g.1 s m i z⟩

theorem Patch.unique (h : Patch x y) (g : Patch x z) : y=z := by
  induction h generalizing z with
  | still s e =>
    cases g with
    | still => rfl
    | split _ f m =>
      rw [s.unique f,m.read] at e;contradiction
  | split _ s m _ _ i j =>
    cases g with
    | still f e => rw [f.unique s,m.read] at e;contradiction
    | split _ f q u t =>
      cases s.unique f
      cases m.read.symm.trans q.read
      rw [m.only q,i u,j t]

theorem Patch.settled (h : Patch x y) : Patch y y := by
  induction h with
  | still s e => exact .still s e
  | split g s m a b i j =>
    obtain ⟨d,k⟩ := m.change a.path b.path
    exact .split (g.down (s.path.trans k))
      (.stop (Ready.stop (.inr (.inl ⟨_,_,d.read⟩)))) d i j

theorem Patch.monotone (h : Patch x y) (g : Patch z t) (p : Path x z) : Path y t := by
  induction h generalizing z t with
  | still => exact p.trans g.path
  | split c s m _ _ i j =>
    obtain ⟨u,e,f⟩ := s.project c p m.stays
    cases g with
    | still b w =>
      obtain ⟨_,_,k⟩ := m.stays u f
      rw [b.unique e,k] at w
      contradiction
    | split _ b n l r =>
      cases e.unique b
      obtain ⟨l',r',k⟩ := m.compare n f
      exact under ((i l l').pair (j r r')) k

theorem original (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits)
    (h : Path (Compile.machine v (Cycle.image p M u) w) x) : ∃! y, Patch x y := by
  have keep : Kept v x := ⟨Markers.Guard.physical v _ _ h,
    Birth.map (Origin.physical v _ _ h) (fun _ _ _ => trivial)⟩
  obtain ⟨_,d⟩ := Patch.existsFrom law ((global law p M u w).down h) keep
  exact ⟨_,d,fun _ e => e.unique d⟩

#print axioms Relay.Early.Mount.compare
#print axioms Relay.Early.Patch.path
#print axioms Relay.Early.Patch.existsFrom
#print axioms Relay.Early.Patch.unique
#print axioms Relay.Early.Patch.settled
#print axioms Relay.Early.Patch.monotone
#print axioms Relay.Early.original
end Relay.Early
