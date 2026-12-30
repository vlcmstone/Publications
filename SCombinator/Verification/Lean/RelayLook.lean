import RelayFrontier

/- The physical reader visits only the left column up to its oldest
   successful 8. In particular it never enters a speculative operand. -/
namespace Relay.Look
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Markers (note Detached)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {r : List Tree}

def scan : Tree → List Nat × Option Tree
  | S => ([],none)
  | app f a =>
    match note a with
    | none => scan f
    | some i => if i=8 then ([],some f) else (i::(scan f).1,(scan f).2)

def arms : Option Tree → Option (Tree × Tree)
  | some (app l r) => if 3≤ar l then some (l,r) else none
  | _ => none

def Hinge (r : List Tree) (ids : List Nat) :=
  ∃ tag l, r=tag::l ∧ note tag=some 8 ∧ Detach.Both l ids []

theorem cons (x a : Tree) (r : List Tree) : chain x (a::r)=chain (app x a) r := rfl

theorem keep (g : Detached r ids) (k : 8∉ids) (x : Tree) :
    scan (chain x r)=(ids++(scan x).1,(scan x).2) := by
  induction g generalizing x with
  | nil => simp [chain]
  | live i y p z m _ ih =>
    have f : i≠8 := by intro e; subst i; simp at k
    have d := Markers.exactNote i m y p z (.nil _)
    rw [cons,ih (fun u => k (List.mem_append_left _ u)),scan,d]
    simp [f]
  | skip i y z _ ih =>
    rw [cons,ih k,scan,Markers.none (fun j => Markers.bad i j y z (.nil _))]
  | admin a _ q _ ih =>
    rw [cons,ih k,scan,Markers.none (fun j => Markers.ignore j q)]

theorem fork (g : Hinge r ids) (k : 8∉ids) :
    scan (duo a b r)=(ids,some (app a b)) := by
  obtain ⟨t,l,rfl,h,q⟩ := g
  unfold duo
  rw [cons,keep q.1 k,scan,h]
  simp

theorem clear (a : Tree) (h : Markers.plain a) (x : Tree) :
    scan (app x a)=scan x := by rw [scan,Markers.none (fun j => Markers.ignore j h)]

theorem unwrap (v : Version) (r w : Bits) (x : Tree) :
    scan (chain x (extra v r w))=scan x := by
  unfold extra
  simp only [chain,List.foldl_cons,List.foldl_nil]
  rw [scan,show note (Boot.pad (Blocks.body v (Compile.store v r) w))=none from rfl]
  exact clear _ (by intro i e; cases e) _

theorem openNode (q : Node v p M u c ids x) (g : 8∉ids) :
    3≤ar x ∧ scan x=(ids,none) := by
  obtain ⟨_,_,z,l,_,o,_,rfl⟩ := q
  refine ⟨Start.active _ _ _ _,?_⟩
  unfold Start.cursor
  rw [keep o.1 g,clear _ (by intro i e;cases e)]
  have f : scan (Compile.program v Rows.rows)=([],none) := rfl
  rw [f]
  simp

theorem halt {w : Bits} (q : Done v w x) :
    3≤ar x ∧ scan x=([],none) ∧ Beacon.On x ∧ Interfaces.stream x=w := by
  obtain ⟨⟨z,l,rfl,o⟩,e⟩ := q
  refine ⟨Start.active _ _ _ _,?_,e _ (.nil _)⟩
  unfold Start.cursor
  rw [keep o.1 (by simp),clear _ (by intro i e;cases e)]
  rfl

theorem packet (p z : Fin n) (w d : Bool) : 8∉Canopy.packet p z w d := by
  simp only [Canopy.packet,Events.code,List.mem_cons,List.mem_append,List.mem_map]
  rintro h
  rcases h with h|⟨b,_,h⟩|h
  · cases w <;> cases d <;> contradiction
  · cases b <;> contradiction
  · simp at h

#print axioms Relay.Look.keep
#print axioms Relay.Look.fork
#print axioms Relay.Look.unwrap
#print axioms Relay.Look.openNode
#print axioms Relay.Look.halt
#print axioms Relay.Look.packet
end Relay.Look
