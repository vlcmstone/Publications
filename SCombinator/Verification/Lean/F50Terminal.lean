import F50Arms
import RelayOneEdge

/- Finite source trees whose requested leaves are *all* terminal.
   No statement about nonterminal publications, promotion, or arbitrary
   earlier reducts is needed for this particular physical product. -/
namespace Fixed50.Subtree
open Bare Bare.Tree Relay Physical Free
open Relay.Fibre (Live)
open Relay.Look (Label)
open Relay.Report (action)
open Contract (chain)
open Fixed50.Cube (Layout Mask)
open LeftmostH (Step)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {c : Tape.Cfg n}
  {i : Bool} {x y : Tree} {d e : List (Nat × Word)} {w : Word} {f g : Mask → Tree}

inductive Complete (M : ROM.Machine n) : Label n → List (Nat × Word) → Prop where
  | endAt (j : Nat) (c : Tape.Cfg n) (w : Word) : Complete M (c,some w) [(j,w)]
  | fork {d e : List (Nat × Word)} {c : Tape.Cfg n} :
      Complete M (action M false c) d → Complete M (action M true c) e →
      Complete M (c,none) (d++e)

def From (p : Fin n) (M : ROM.Machine n) (l : Label n) (x : Tree) :=
  match l.2 with
  | none => ∃ y, Path x y ∧ Node p M l.1 y
  | some w => Pending x w

theorem child (r : Response p M c i x) : From p M (action M i c) x := by
  unfold Response at r
  unfold action
  cases u : M i c.q c.a with
  | none => rw [u] at r;exact r
  | some k =>
    obtain ⟨q,b,d⟩ := k
    rw [u] at r
    exact r

/-- A fixed occurrence path in the unfolded term. Its navigation does
    not consult the bits of the vertex. -/
def project : Word → Tree → Tree
  | [],x => x
  | _::s,S => project s S
  | i::s,app x y => project s (bif i then y else x)

def Seen (d : List (Nat × Word)) (f : Mask → Tree) :=
  ∀ j w, (j,w) ∈ d → ∃ s : Word, ∃ t u : Tree,
    (∀ a, project s (f a)=if a j then u else t) ∧ ¬Beacon.On t ∧ Step t u ∧
    ∀ y, Path u y → Beacon.On y ∧ Durable.read y=w

theorem appendCut (r : List Tree) (s : Word) (x : Tree) :
    project (List.replicate r.length false ++ s) (chain x r) = project s x := by
  induction r generalizing s x with
  | nil => rfl
  | cons a r ih =>
    rw [List.length_cons,List.replicate_succ',List.append_assoc]
    exact ih (s:=false::s) (x:=app x a)

theorem Seen.extend (h : Seen d f) (r : List Tree) : Seen d (fun b => chain (f b) r) := by
  intro j w m
  obtain ⟨s,t,u,k,b⟩ := h j w m
  exact ⟨List.replicate r.length false ++ s,t,u,fun a => (appendCut _ _ _).trans (k a),b⟩

theorem Seen.join (h : Seen d f) (k : Seen e g) :
    Seen (d++e) (fun b => app (f b) (g b)) := by
  intro j w m
  rcases List.mem_append.mp m with u|u
  · obtain ⟨s,t,y,a,b⟩ := h j w u
    exact ⟨false::s,t,y,a,b⟩
  · obtain ⟨s,t,y,a,b⟩ := k j w u
    exact ⟨true::s,t,y,a,b⟩

def Product (x : Tree) (d : List (Nat × Word)) :=
  Live x ∧ ∃ f, Layout (d.map Prod.fst) x f ∧ Seen d f

theorem build {l} (plan : Complete M l d) (h : From p M l x) : Product x d := by
  induction plan generalizing x with
  | endAt j c w =>
    have u : Pending x w := h
    obtain ⟨t,y,path,off,step,live,sticky⟩ := terminal u
    have irreversible : ¬Path y t := fun k => off (sticky _ k).1
    exact ⟨live.up (path.trans (.more step (.nil _))),_,
      .wait path (.last j step irreversible),by
        intro i v m
        cases List.mem_singleton.mp m
        exact ⟨[],t,y,fun _ => rfl,off,step,sticky⟩⟩
  | @fork d e c _ _ ih jh =>
    change ∃ t, Path x t ∧ Node p M c t at h
    obtain ⟨t,k,z⟩ := h
    obtain ⟨br,r,f,b⟩ := divide z
    obtain ⟨v,F,m,g⟩ := ih (child (b false))
    obtain ⟨_,G,q,u⟩ := jh (child (b true))
    have go := k.trans f
    refine ⟨((v.ap (br true)).extra r).up go,_,?_,(g.join u).extend r⟩
    rw [List.map_append]
    exact Gate.prepare_frontier go v m q

theorem realize (p : Fin n) (M : ROM.Machine n) (z : Word)
    (plan : Complete M (Contract.input p z,none) d) : Product (atInput p M z) d := by
  obtain ⟨t,h,v⟩ := launch p M z
  have g : From p M (Contract.input p z,none) t := ⟨t,.nil _,v⟩
  obtain ⟨u,F,l,s⟩ := build plan g
  exact ⟨(u.extra _).up h,_,.wait h (Gate.tail l u _),s.extend _⟩

#print axioms Fixed50.Subtree.child
#print axioms Fixed50.Subtree.appendCut
#print axioms Fixed50.Subtree.Seen.extend
#print axioms Fixed50.Subtree.Seen.join
#print axioms Fixed50.Subtree.build
#print axioms Fixed50.Subtree.realize
end Fixed50.Subtree
