import RelayLook

/- Distinguish the very first slot of the tail. Detached alone would
   allow silent arguments on the inside of 8. Here the opening and the
   split are consecutive head contractions, so no such gap exists. -/
namespace Relay.Service
open Bare Bare.Tree Compile Rows
open Growth (LargePath)
open Contract (chain)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u : State} {i : Row} {x y z : Tree}
  {l : List Tree} {a b rest : List Row} {ids : List Nat}

open Bifurcate (fork choice)
open Alternate (endRow)
open Debris (safe)

def ClosePair (v : Version) (s : State) (ids : List Nat) (t : Tree) :=
  ∃ (br : Bool → Tree) (r : List Tree), t=duo (br false) (br true) r ∧
    Detach.Both r (ids++[8]) s.out ∧ Look.Hinge r ids ∧
    (∀ bit, ∃ n y, 0<n ∧ LargePath 2 n (br bit) y ∧ At v rows (child s bit) [] y)

theorem junction (law : Laws v) (g : At v (fork::rest) s ids x) (d : rows=a++fork::rest)
    (onRow : enabled fork s=true) (out : s.out=[]) :
    ∃ n y, 0<n ∧ LargePath 2 n x y ∧ ClosePair v s ids y := by
  obtain ⟨m,c,z,l,_,b,mem,o,h,t⟩ := gateAt d g
  let k := ready v rest z c true
  let r := Boot.tail 8 k::l
  let br := fun i => arm v (endRow i) rest z c true
  have big : Drive.Big k := Stacks.bret (Debris.bySnap (Stacks.prog v rest) mem.size).1
    (Ledger.rhs b.1 (Stacks.prog v rows) true)
  unfold Debris.gate Route.carrier at h t
  rw [onRow] at h t
  let P := pen v fork
  have left : LargePath 2 1 (chain (app (stamp fork P) k) l) (chain (app P k) r) :=
    Detach.pay P (Boot.marker 8) big l
  have right : LargePath 2 1 (chain (app P k) r) (duo (br false) (br true) r) :=
    Detach.pay (Ledger.selected v fork) (Ledger.selected v Alternate.high) big r
  have f := safe right (safe left h)
  have both : Detach.Both r (ids++[8]) s.out :=
    ⟨.live 8 (Engine.Y (program v rest) z) (controller v) c (by decide) o.1,
      .admin _ (Stacks.extend (Well.mark 8) big).1.1 o.2⟩
  have sy : Markers.safe (app (br false) (br true)) := Detach.under r f
  have pin : Look.Hinge r ids := by
    refine ⟨_,_,rfl,?_,?_⟩
    · exact Markers.exactNote 8 (by decide) (Engine.Y (program v rest) z)
        (controller v) c (.nil _)
    · rw [out] at o
      exact o
  refine ⟨m+(1+1),_,by omega,Drive.comp t (Drive.comp left right),br,r,rfl,both,pin,?_⟩
  intro i
  obtain ⟨w,j⟩ := laws law i
  have e := (Alternate.active s i).trans onRow
  have res : (child s i).out=[] := by unfold child; rw [Alternate.results];exact out
  have log : Detach.Both [] [] (child s i).out := by rw [res]; exact ⟨.nil,.nil⟩
  have s' : Markers.safe (br i) := by cases i;exact sy.1;exact sy.2.1
  exact hit w j e (Alternate.legal s i) mem b (rest:=rest) log s'

theorem forkJunction (law : Laws v) (g : At v rows s ids x) (q : step s=some (8,u))
    (out : s.out=[]) :
    ∃ n y, 0<n ∧ LargePath 2 n x y ∧ ClosePair v s ids y := by
  obtain ⟨a,i,t,_,_,d,f,k,_,_,tag,_⟩ := Rows.first q
  have eq := Attribution.unique (by rw [d];simp : i∈rows) Bifurcate.present tag.symm
  subst i
  have b : rows = ([] ++ a) ++ fork::t := d
  have r : At v (a++fork::t) s ids x := d ▸ g
  obtain ⟨_,_,p,j⟩ := bypass law b f r
  obtain ⟨_,_,pos,h,a⟩ := junction law j d k out
  exact ⟨_,_,Nat.add_pos_right _ pos,Drive.comp p h,a⟩


#print axioms Relay.Service.junction
#print axioms Relay.Service.forkJunction
end Relay.Service

namespace Relay.Canopy
open Rows Service Bare Bare.Tree Compile
open Growth (LargePath)
open Blocks (Version)
open _root_.Relay.Cycle (scan config image)
open ROM (little rename)
open Search (Bits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y : Tree}

theorem focus (law : Laws v) (g : Node v p M u c ids x) :
    ∃ (m : Nat) (br : Bool → Tree) (r : List Tree), 0<m ∧ LargePath 2 m x (duo (br false) (br true) r) ∧
      Detach.Both r (ids++[8]) [] ∧ Look.Hinge r ids ∧
      (∀ i, ∃ y, Free.Path (br i) y ∧ Outcome v p M u c i y) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (image p M u)
  obtain ⟨m,_,pos,f,w⟩ := Service.one law k h
  have eq : add ids j=ids := ite_eq_right q
  rw [eq] at w
  obtain ⟨a,_,_,b,br,tail,rfl,both,pin,t⟩ := forkJunction law w d rfl
  refine ⟨m+a,br,tail,by omega,Drive.comp f b,both,pin,?_⟩
  intro i
  obtain ⟨_,_,_,q,h⟩ := t i
  obtain ⟨_,e,g⟩ := descend law s r l i h
  exact ⟨_,(Debris.reach q).trans e,g⟩

theorem present (law : Laws v) (g : Node v p M u c ids x) :
    ∃ a b r, Free.Path x (duo a b r) ∧ Detach.Both r (ids++[8]) [] ∧ Look.Hinge r ids ∧
      Outcome v p M u c false a ∧ Outcome v p M u c true b := by
  obtain ⟨_,br,r,_,f,h,pin,k⟩ := focus law g
  obtain ⟨_,e,s⟩ := k false
  obtain ⟨_,d,t⟩ := k true
  exact ⟨_,_,_,(Debris.reach f).trans (Free.under (e.pair d) (Free.same r)),h,pin,s,t⟩


#print axioms Relay.Canopy.focus
#print axioms Relay.Canopy.present
end Relay.Canopy
