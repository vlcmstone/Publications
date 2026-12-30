import RelayVisits

/- Stop the head calculation exactly at the physical split. The two
   new cursors start without the inherited external log, retained once
   outside the application. This is where the proof uses the high grid. -/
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

def child (s : State) (b : Bool) := update (endRow b) (choice b) s
theorem laws (law : Laws v) (bit : Bool) :
    Writer v (endRow bit) ∧ Layers.Layer v (endRow bit) (choice bit) := by
  cases bit
  · exact ⟨law.writes fork Bifurcate.present,
      law.next fork Bifurcate.present (choice false) [choice true] rfl⟩
  · exact law.alternate

def duo (a b : Tree) (r : List Tree) := chain (app a b) r
def Neighbours (v : Version) (s : State) (ids : List Nat) (t : Tree) :=
  ∃ (br : Bool → Tree) (r : List Tree), t=duo (br false) (br true) r ∧
    Detach.Both r (ids++[8]) s.out ∧
    (∀ bit, ∃ n y, 0<n ∧ LargePath 2 n (br bit) y ∧ At v rows (child s bit) [] y)

theorem split (law : Laws v) (g : At v (fork::rest) s ids x) (d : rows=a++fork::rest)
    (onRow : enabled fork s=true) (out : s.out=[]) :
    ∃ n y, 0<n ∧ LargePath 2 n x y ∧ Neighbours v s ids y := by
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
  refine ⟨m+(1+1),_,by omega,Drive.comp t (Drive.comp left right),br,r,rfl,both,?_⟩
  intro i
  obtain ⟨w,j⟩ := laws law i
  have e := (Alternate.active s i).trans onRow
  have res : (child s i).out=[] := by unfold child; rw [Alternate.results];exact out
  have log : Detach.Both [] [] (child s i).out := by rw [res]; exact ⟨.nil,.nil⟩
  have s' : Markers.safe (br i) := by cases i;exact sy.1;exact sy.2.1
  exact hit w j e (Alternate.legal s i) mem b (rest:=rest) log s'

theorem forkStep (law : Laws v) (g : At v rows s ids x) (q : step s=some (8,u))
    (out : s.out=[]) :
    ∃ n y, 0<n ∧ LargePath 2 n x y ∧ Neighbours v s ids y := by
  obtain ⟨a,i,t,_,_,d,f,k,_,_,tag,_⟩ := Rows.first q
  have eq := Attribution.unique (by rw [d];simp : i∈rows) Bifurcate.present tag.symm
  subst i
  have b : rows = ([] ++ a) ++ fork::t := d
  have r : At v (a++fork::t) s ids x := d ▸ g
  obtain ⟨_,_,p,j⟩ := bypass law b f r
  obtain ⟨_,_,pos,h,a⟩ := split law j d k out
  exact ⟨_,_,Nat.add_pos_right _ pos,Drive.comp p h,a⟩

#print axioms Relay.Service.laws
#print axioms Relay.Service.split
#print axioms Relay.Service.forkStep
end Relay.Service
