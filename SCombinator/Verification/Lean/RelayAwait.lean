import RelayMaterial

/- A path to a waiting cut (or a terminal) rules out an open answer
   now. Only one such path is required. This is the key additional
   invariant for witnesses already used by the structural reader. -/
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

open Rows Compile
open Bifurcate (fork)
open Canopy (Outcome Shape Done)
open Forest (Wait Side)
open Growth (LargePath)

def Later (x : Tree) := ∃ y, Path x y ∧ ¬Clear y ∧ arms (scan y).2=none

theorem Later.before (h : Later y) (f : Path x y) : Later x := by
  obtain ⟨_,k,p⟩ := h
  exact ⟨_,f.trans k,p⟩

theorem Later.still (h : Later x) (g : Promise P x) : Patch x x := by
  obtain ⟨y,d⟩ := (g.1 x (.nil _)).1
  cases t : arms (scan y).2 with
  | none => exact .still d t
  | some z =>
    obtain ⟨a,b⟩ := z
    obtain ⟨_,m,_⟩ := g.2 y d.path a b t
    obtain ⟨_,f,e,k⟩ := h
    obtain ⟨_,s,l⟩ := d.project g.1 f m.stays
    cases s.unique (.stop e)
    obtain ⟨_,_,u⟩ := m.stays _ l
    rw [k] at u;contradiction

theorem finalPoint (d : Done v w x) : Later x := by
  obtain ⟨_,f,g,_⟩ := Look.halt d
  exact ⟨x,.nil _,fun h => h.2 g,by rw [f];rfl⟩

theorem gate {s : Rows.State} {prev rest : List Row}
    (g : Service.At v (fork::rest) s ids x) (d : rows=prev++fork::rest)
    (onRow : enabled fork s=true) (out : s.out=[]) (k : 8∉ids) : Later x := by
  obtain ⟨m,c,z,l,_,b,mem,o,_,t⟩ := Service.gateAt d g
  let a := Service.ready v rest z c true
  let r := Boot.tail 8 a::l
  have big : Drive.Big a := Stacks.bret (Debris.bySnap (Stacks.prog v rest) mem.size).1
    (Ledger.rhs b.1 (Stacks.prog v rows) true)
  unfold Debris.gate Route.carrier at t
  rw [onRow] at t
  let b₈ := pen v fork
  have left : LargePath 2 1 (chain (app (stamp fork b₈) a) l) (chain (app b₈ a) r) :=
    Detach.pay b₈ (Boot.marker 8) big l
  rw [out] at o
  have j : Look.Hinge r ids :=
    ⟨_,_,rfl,Markers.exactNote 8 (by decide) (Engine.Y (program v rest) z)
      (controller v) c (.nil _),o⟩
  have f := Look.fork (a:=b₈) (b:=a) j k
  refine ⟨duo b₈ a r,(Debris.reach t).trans (Debris.reach left),?_,?_⟩
  · intro h
    have e := h.1
    rw [f] at e;contradiction
  · rw [f];rfl

theorem cursor (law : Laws v) (g : Canopy.Node v p M u c ids x) (k : 8∉ids) : Later x := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,h⟩ := g
  obtain ⟨j,f,q,e⟩ := Canopy.scanStep p s r l (Cycle.image p M u)
  obtain ⟨_,_,_,t,w⟩ := Service.one law h f
  have eq : Service.add ids j=ids := ite_eq_right q
  rw [eq] at w
  apply Later.before _ (Debris.reach t)
  obtain ⟨a,i,t,_,_,d,b,h,_,_,tag,_⟩ := Rows.first e
  have same := Attribution.unique (by rw [d];simp : i∈rows) Bifurcate.present tag.symm
  subst i
  have r₀ : rows = ([] ++ a) ++ fork::t := d
  have k₀ : Service.At v (a++fork::t) _ ids _ := d ▸ w
  obtain ⟨_,_,p,j⟩ := Service.bypass law r₀ b k₀
  exact (gate j d h rfl k).before (Debris.reach p)

theorem wait (law : Laws v) (h : Wait v p M u c i x) : Later x := by
  obtain ⟨_,_,_,y,f,d⟩ := h
  apply Later.before _ f
  unfold Outcome at d
  split at d
  · exact finalPoint d
  · exact cursor law d (Look.packet _ _ _ _)

#print axioms Relay.Early.Later.still
#print axioms Relay.Early.finalPoint
#print axioms Relay.Early.gate
#print axioms Relay.Early.cursor
#print axioms Relay.Early.wait
end Relay.Early
