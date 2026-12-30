import RelayVeilVisits

/- The fork has an intermediate open tag before its two arms exist.
   The residual spine there still has arity three, after any changes
   confined to arguments. Only the next head step reveals a pair. -/
namespace Relay.SignalPath
open Bare Bare.Tree Compile Rows
open Service (Laws add keep Log ready arm)
open Contract (chain)
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s u : State} {i : Row} {x y z : Tree}
  {l : List Tree} {a b rest : List Row} {ids : List Nat}

open Bifurcate (fork choice)
open Alternate (endRow)
open Service (duo child laws)
open Growth (LargePath)
open Look (scan arms)
open Placement (Initial)

theorem below (l : List Tree) (h : Clean.Good (chain x l)) : Clean.Good x := by
  induction l generalizing x with
  | nil => exact h
  | cons a r ih =>
    have t := ih (x:=app x a) h
    exact ⟨t.1.1,t.2.1⟩

theorem pending {f g : Tree} {r : List Tree}
    (h : Look.Hinge r ids) (k : Detach.Both r (ids++[8]) []) (e : 8∉ids)
    (a : Clean.Good (chain (app (app (app S f) g) x) r))
    (p : Growth.broad 2 (chain (app (app (app S f) g) x) r))
    (t : Free.Rel (args (chain (app (app (app S f) g) x) r) []) (args y [])) :
    Hidden ids y := by
  have off : ¬Beacon.On y := fun m =>
    Clean.notDup p (Clean.covered a.2 ((Beacon.transport t 2).mpr m))
  obtain ⟨z,l,rfl,j,d⟩ := split t
  have w : chain S (args z [])=z := Contract.build z []
  generalize args z []=b at j w
  change Free.Rel [f,g,x] b at j
  cases j with
  | @cons _ x₁ _ _ _ j =>
    cases j with
    | @cons _ x₂ _ _ _ j =>
      cases j with
      | @cons _ x₃ _ _ _ j =>
        cases j
        subst z
        have b := Fibre.held e h k d (app (app S x₁) x₂) x₃
        refine ⟨?_,?_,off⟩
        · exact congrArg Prod.fst b
        · change arms (scan (Service.duo (app (app S x₁) x₂) x₃ l)).2=none
          rw [b];rfl

def Pinned (ids : List Nat) (x y : Tree) :=
  Tour ids ids x y ∧ ∃ t, Free.Path x t ∧ H t=some y

theorem Pinned.before (h : Tour ids ids x y) (k : Pinned ids y z) : Pinned ids x z := by
  obtain ⟨i,_,j,f⟩ := k
  exact ⟨h.join i,_,h.path.trans j,f⟩

def ClosePair (v : Version) (s : State) (ids : List Nat) (t : Tree) :=
  ∃ (br : Bool → Tree) (r : List Tree), t=duo (br false) (br true) r ∧
    Detach.Both r (ids++[8]) [] ∧ Look.Hinge r ids ∧
    (∀ bit, ∃ y, Tour [] [] (br bit) y ∧ At v rows (child s bit) [] y)

theorem junction (law : Laws v) (g : At v (fork::rest) s ids x) (d : rows=a++fork::rest)
    (onRow : enabled fork s=true) (out : s.out=[]) :
    ∃ y, Pinned ids x y ∧ ClosePair v s ids y := by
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
  have gg := below r (x:=app (br false) (br true)) (Clean.trace ok right).2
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
  refine ⟨_,Pinned.before t ?_,br,r,rfl,both,pin,?_⟩
  · cases left with
    | go h₁ p₁ t₁ =>
      cases t₁
      cases right with
      | go h₂ p₂ t₂ =>
        cases t₂
        refine ⟨.go h₁ (List.prefix_refl _) (fun _ q => hide h p₁ q)
          (.go h₂ (List.prefix_refl _) ?_ (.nil _ _)),_,.more (Free.headStep h₁) (.nil _),h₂⟩
        exact fun _ q => pending (f:=Ledger.selected v fork) (g:=Ledger.selected v Alternate.high)
          (x:=k) pin both h.2.2.2.2 ok p₂ q
  · intro i
    obtain ⟨w,j⟩ := laws law i
    have e := (Alternate.active s i).trans onRow
    have res : (child s i).out=[] := by unfold child; rw [Alternate.results];exact out
    have log : Detach.Both [] [] (child s i).out := by rw [res]; exact ⟨.nil,.nil⟩
    have start : Front v (br i) [] [] (child s i).out := by
      cases i
      · exact ⟨initial.1,sy.1,⟨gg.1.1,gg.2.1⟩,log,by simp⟩
      · exact ⟨initial.2.1,sy.2.1,⟨gg.1.2.1,gg.2.2.1⟩,log,by simp⟩
    exact hit w j e (Alternate.legal s i) mem b (rest:=rest) (l:=[]) start

theorem forkJunction (law : Laws v) (g : At v rows s ids x) (q : step s=some (8,u))
    (out : s.out=[]) : ∃ y, Pinned ids x y ∧ ClosePair v s ids y := by
  obtain ⟨a,i,t,_,_,d,f,k,_,_,tag,_⟩ := Rows.first q
  have eq := Attribution.unique (by rw [d];simp : i∈rows) Bifurcate.present tag.symm
  subst i
  have b : rows = ([] ++ a) ++ fork::t := d
  have r : At v (a++fork::t) s ids x := d ▸ g
  obtain ⟨_,p,j⟩ := bypass law b f r
  obtain ⟨_,h,a⟩ := junction law j d k out
  exact ⟨_,Pinned.before p h,a⟩

#print axioms Relay.SignalPath.pending
#print axioms Relay.SignalPath.junction
#print axioms Relay.SignalPath.forkJunction
end Relay.SignalPath
