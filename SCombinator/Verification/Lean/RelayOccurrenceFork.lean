import RelayOccurrenceVisits
import RelayVeilFork

/- Stop one contraction before the two arms. That last contraction
   creates them at the same time even when all fields have developed. -/
/- Specialization of RelayRadiusFork to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Fresh (Level atLevel Develop Rim Cut cutSteps firstCut crossing)
open SignalPath (Front retainCall Hidden)
open Free (Path Rel)
open Bare Bare.Tree Compile Rows
open Service (Laws add keep Log ready arm)
open Contract (chain)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u : State} {i : Row} {x y : Level}
  {l : List Tree} {a b rest : List Row} {ids : List Nat}

open Bifurcate (fork choice)
open Alternate (endRow)
open Service (duo child laws)
open Growth (LargePath)
open Look (scan arms)
open Placement (Initial)


theorem thirdOp (l : List Tree) {a k : Tree}
    (h : Growth.third (app a k)=k) : Growth.third (app (Input.op a l) k)=k := by
  induction l generalizing a with
  | nil => exact h
  | cons b r ih =>
    exact ih (a:=Input.I a [S,OutputGuard.T,Input.D3 b]) rfl

theorem thirdWriter (v : Version) (i : Bool) (k : Tree) :
    Growth.third (app (Packets.writer v .fork (choice i)) k)=k := by
  apply thirdOp
  rfl

theorem blank {k t : Tree} {bit : Bool} (f : Drive.Big k)
    (g : Front v (app (Packets.writer v .fork (choice bit)) k) [] [] [])
    (p : Rim (app (Packets.writer v .fork (choice bit)) k) t) :
    Hidden [] t := by
  cases p with
  | @keep _ _ a b u w =>
    have e := Attribution.write v .fork (choice bit) a u
    subst a
    refine SignalPath.hide g (Start.wide ?_) ?_
    · change Growth.third (app (Packets.writer v .fork (choice bit)) k) ≠ S
      rw [thirdWriter]; exact f.2
    · exact Free.preArgs _ (.cons w .nil)

def Door (ids : List Nat) (u : Level) (br : Bool → Tree) :=
  ∃ f g a, u.1=app (app (app S f) g) a ∧ br false=app f a ∧ br true=app g a ∧
    Detach.Both u.2 (ids++[8]) [] ∧ Look.Hinge u.2 ids ∧ 8∉ids ∧
    ∀ i t, Rim (br i) t → Hidden [] t

def ClosePair (v : Version) (s : State) (ids : List Nat) (t : Level) :=
  ∃ br, Door ids t br ∧
    ∀ bit, ∃ y, Trip [] [] (br bit,[]) y ∧ At v rows (child s bit) [] y

theorem junction (law : Laws v) (g : At v (fork::rest) s ids x) (d : rows=a++fork::rest)
    (onRow : enabled fork s=true) (out : s.out=[]) :
    ∃ y, Trip ids ids x y ∧ ClosePair v s ids y := by
  obtain ⟨c,z,l,b,mem,h,t⟩ := gateAt d g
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
  have mid := Debris.safe left h.2.1
  have f := Debris.safe right mid
  have ok := (Clean.trace h.2.2.1 left).2
  have gg := SignalPath.below r (x:=app (br false) (br true)) (Clean.trace ok right).2
  have o := h.2.2.2.1
  rw [out] at o
  have both : Detach.Both r (ids++[8]) [] :=
    ⟨.live 8 (Engine.Y (program v rest) z) (controller v) c (by decide) o.1,
      .admin _ (Stacks.extend (Well.mark 8) big).1.1 o.2⟩
  have sy : Markers.safe (app (br false) (br true)) := Detach.under r f
  have pin : Look.Hinge r ids := by
    refine ⟨_,_,rfl,?_,o⟩
    exact Markers.exactNote 8 (by decide) (Engine.Y (program v rest) z)
      (controller v) c (.nil _)
  have keep : Initial v (app P k) :=
    retainCall (h:=P) (y:=Boot.marker 8) (c:=k) h.1
  have close : Veil.Closed (app P k) (app (br false) (br true)) :=
    .fire (Ledger.selected v fork) (Ledger.selected v Alternate.high) k
      (.inr (Origin.write (V:=v) v .fork (choice true)).2.2)
  have initial := close.initial (Detach.under r mid) keep
  have start (i : Bool) : Front v (br i) [] [] [] := by
    cases i
    · exact ⟨initial.1,sy.1,⟨gg.1.1,gg.2.1⟩,⟨.nil,.nil⟩,by simp⟩
    · exact ⟨initial.2.1,sy.2.1,⟨gg.1.2.1,gg.2.2.1⟩,⟨.nil,.nil⟩,by simp⟩
  refine ⟨(app P k,r),t.join ?_,br,
    ⟨Ledger.selected v fork,Ledger.selected v Alternate.high,k,rfl,rfl,rfl,
     both,pin,h.2.2.2.2,?_⟩,?_⟩
  · cases left with
    | go h₁ p₁ t₁ =>
      cases t₁
      exact tagStep (firstCut h h₁ p₁)
        (.go h₁ (List.prefix_refl _) (fun _ q => SignalPath.hide h p₁ q) (.nil _ _))
  · intro i t e
    cases i
    · exact blank (bit:=false) big (start false) e
    · exact blank (bit:=true) big (start true) e
  · intro i
    obtain ⟨w,j⟩ := laws law i
    have e := (Alternate.active s i).trans onRow
    have res : (child s i).out=[] := by unfold child; rw [Alternate.results];exact out
    have o : Front v (br i) [] [] (child s i).out := by rw [res];exact start i
    exact hit w j e (Alternate.legal s i) mem b (rest:=rest) (l:=[]) o

theorem forkJunction (law : Laws v) (g : At v rows s ids x) (q : step s=some (8,u))
    (out : s.out=[]) : ∃ y, Trip ids ids x y ∧ ClosePair v s ids y := by
  obtain ⟨a,i,t,_,_,d,f,k,_,_,tag,_⟩ := Rows.first q
  have eq := Attribution.unique (by rw [d];simp : i∈rows) Bifurcate.present tag.symm
  subst i
  have b : rows = ([] ++ a) ++ fork::t := d
  have r : At v (a++fork::t) s ids x := d ▸ g
  obtain ⟨_,p,j⟩ := bypass law b f r
  obtain ⟨_,h,a⟩ := junction law j d k out
  exact ⟨_,p.join h,a⟩

#print axioms Relay.Occurrence.thirdWriter
#print axioms Relay.Occurrence.blank
#print axioms Relay.Occurrence.junction
#print axioms Relay.Occurrence.forkJunction
end Relay.Occurrence
