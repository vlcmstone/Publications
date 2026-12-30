import RelayEarlyVisits

/- The fork admits exactly one intermediate case with a positive 8.
   After its head step, both ordered arms meet the same contract. -/
namespace Relay.Early
open SignalPath (Front At below retainCall split)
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

theorem pending {f g : Tree} {r : List Tree}
    (h : Look.Hinge r ids) (k : Detach.Both r (ids++[8]) []) (e : 8∉ids)
    (a : Clean.Good (chain (app (app (app S f) g) x) r))
    (p : Growth.broad 2 (chain (app (app (app S f) g) x) r))
    : Precise ids (chain (app (app (app S f) g) x) r) := by
  right
  intro y t
  refine ⟨SignalPath.pending h k e a p t,?_⟩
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
        exact ⟨x₁,x₂,x₃,congrArg Prod.snd b⟩

def Pinned (ids : List Nat) (x y : Tree) :=
  Tour ids ids x y ∧ ∃ t, Free.Path x t ∧ H t=some y

theorem Pinned.before (h : Tour ids ids x y) (k : Pinned ids y z) : Pinned ids x z := by
  obtain ⟨i,_,j,f⟩ := k
  exact ⟨h.join i,_,h.old.path.trans j,f⟩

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
        refine ⟨.go h₁ (List.prefix_refl _) (hide h p₁)
          (.go h₂ (List.prefix_refl _) ?_ (.nil _ _)),_,.more (Free.headStep h₁) (.nil _),h₂⟩
        exact pending (f:=Ledger.selected v fork) (g:=Ledger.selected v Alternate.high)
          (x:=k) pin both h.2.2.2.2 ok p₂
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

#print axioms Relay.Early.pending
#print axioms Relay.Early.Pinned.before
#print axioms Relay.Early.junction
#print axioms Relay.Early.forkJunction
end Relay.Early

namespace Relay.Early
open SignalPath (At Node)
open Rows Bare Bare.Tree Compile
open Canopy (packet before opened Done scanStep)
open Service (child duo finish add Laws)
open Blocks (Version)
open _root_.Relay.Cycle (scan config image)
open ROM (little rename)
open Search (Bits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y : Tree} {i : Bool}

def Arm (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (c : Tape.Cfg n)
    (i : Bool) (x : Tree) :=
  match M i c.q c.a with
  | none => ∃ y, Tour [] [] x y ∧ Done v (Cycle.result c) y
  | some (z,w,d) => ∃ y, Tour [] (packet p z w d) x y ∧
      Node v p M u (Tape.move c z w d) (packet p z w d) y

theorem pre (g : Tour [] [] x y) (d : Arm v p M u c i y) : Arm v p M u c i x := by
  unfold Arm at d ⊢
  cases h : M i c.q c.a with
  | none => rw [h] at d;obtain ⟨_,e,t⟩ := d;exact ⟨_,g.join e,t⟩
  | some t =>
    obtain ⟨z,w,b⟩ := t
    rw [h] at d
    obtain ⟨_,e,t⟩ := d;exact ⟨_,g.join e,t⟩

theorem routeLog {s t : Rows.State} (law : Laws v) (g : At v rows s [] x)
    (e : Events.Trace s ids t) (h : 8∉ids) :
    ∃ y, Tour [] ids x y ∧ At v rows t ids y := by
  obtain ⟨_,f,rfl⟩ := e
  exact logPath law f g h

theorem routeEnd {s : Rows.State} (law : Laws v) (g : At v rows s [] x) (q : s.pc = .stop) :
    ∃ y, Tour [] [] x y ∧ Done v s.out y := by
  have a : rows = ([] ++ rows) ++ [] := by simp
  have h : At v (rows++[]) s [] x := by simpa using g
  obtain ⟨_,f,z,l,_,r,rfl⟩ := bypass law a (Rows.stopDisabled q) h
  have j := r.2.2.2.1
  exact ⟨_,f,⟨_,_,rfl,j⟩,(finish (s:=s) (z:=z) (v:=v) j).2⟩

theorem routeArm (law : Laws v) (s : Fin n) (r l : Bits) (i : Bool)
    (g : At v rows (child (before (scan p s r l (image p M u))) i) [] x) :
    Arm v p M u (config s r l) i x := by
  rw [opened] at g
  obtain ⟨y,z,h,q⟩ := ROM.locate p s M (Tape.top r) i u
  unfold Arm
  change (match M i s (Tape.top r) with
    | none => ∃ t, Tour [] [] x t ∧ Done v (Cycle.result (config s r l)) t
    | some (a,b,d) => ∃ t, Tour [] (packet p a b d) x t ∧
        Node v p M u (Tape.move (config s r l) a b d) (packet p a b d) t)
  cases e : M i s (Tape.top r) with
  | none =>
    rw [e,ROM.record] at q
    obtain ⟨t,z'⟩ := Events.absent r y l z
    have path := Events.Trace.join (Events.locate r l q) z'
    obtain ⟨_,f,k⟩ := routeLog law g path (by simp)
    obtain ⟨_,w,j⟩ := routeEnd law k rfl
    have eq : Cycle.result (config s r l) = LogProof.readTape r := by cases r <;> rfl
    rw [eq]
    exact ⟨_,f.join w,j⟩
  | some a =>
    obtain ⟨a,b,d⟩ := a
    rw [e,ROM.record] at q h
    have move := Events.advance b d (little (rename p a).val).reverse y r l z
    rw [List.reverse_reverse,List.append_assoc,← h] at move
    have path := Events.Trace.join (Events.locate r l q) move
    obtain ⟨_,f,k⟩ := routeLog law g path (Look.packet p a b d)
    exact ⟨_,f,_,⟨a,Decision.newR b d r l,Decision.newL b d l,
      (Cycle.effect s a r l b d).symm,rfl⟩,k⟩

theorem focus (law : Laws v) (g : Node v p M u c ids x) :
    ∃ (br : Bool → Tree) (r : List Tree), Pinned ids x (duo (br false) (br true) r) ∧
      Detach.Both r (ids++[8]) [] ∧ Look.Hinge r ids ∧
      ∀ i, Arm v p M u c i (br i) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (image p M u)
  have eq : add ids j=ids := ite_eq_right q
  have no : 8∉ids := by obtain ⟨_,_,_,t,_⟩ := k;exact t.2.2.2.2
  obtain ⟨_,f,w⟩ := one law k h (by rw [eq];exact no)
  rw [eq] at f w
  obtain ⟨_,b,br,tail,rfl,both,pin,t⟩ := forkJunction law w d rfl
  refine ⟨br,tail,Pinned.before f b,both,pin,?_⟩
  intro i
  obtain ⟨_,q,h⟩ := t i
  exact pre q (routeArm law s r l i h)

#print axioms Relay.Early.pre
#print axioms Relay.Early.routeLog
#print axioms Relay.Early.routeEnd
#print axioms Relay.Early.routeArm
#print axioms Relay.Early.focus
end Relay.Early

namespace Relay.Early
open SignalPath (Front At StartAt startAt ten)
open Bare Bare.Tree Compile Free
open Service (extra Laws)
open Blocks (Version)
open Placement (Initial)
open Contract (chain)
open Search (Bits)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {v : Version} {x y z p d : Tree}

theorem init (law : Laws v) (r w : Bits) :
    ∃ b y, StartAt (machine v r w) (chain b (extra v r w)) ∧ Tour [] [] b y ∧
      At v Rows.rows (Local.initial r w) [] y := by
  let p := controller v
  let d := Blocks.body v (store v r) w
  have eq : machine v r w=Boot.seed p d := by unfold machine Compile.data;rw [Compile.concat];rfl
  have h := Origin.initial v r w
  have g := Markers.Guard.physical v r w (.nil _)
  rw [eq] at h g
  obtain ⟨boot,c⟩ := startAt h g
  have boot' : StartAt (machine v r w) (chain (BinaryShell.core p d) (extra v r w)) := by
    rw [eq];exact boot
  have s := Detach.under _ (Markers.Guard.physical v r w boot'.1)
  have f : Front v (BinaryShell.core p d) [] [] [] :=
    ⟨c,s,(Fabric.valid v r w).2,⟨.nil,.nil⟩,by simp⟩
  obtain ⟨q,a⟩ := noNews f (ten p d)
  obtain ⟨l,h,g⟩ := Veil.initial v r w
  obtain ⟨u,t⟩ := Layers.history law.start law.next h
  obtain ⟨j,n⟩ := Fabric.loaded v r w
  have k : Markers.safe (chain (app p (Start.request (Start.bank v r w))) (Start.waste p d)) :=
    a.2.1
  exact ⟨_,_,boot',q,_,_,⟨l,u,t,g⟩,⟨Veil.under (Start.waste p d) a.1,k,a.2.2.1,
    ⟨Service.silentList (Service.plainWaste p d) (Debris.fields k),
      Start.quiet p d (Fabric.compiled v Rows.rows) j n⟩,by simp⟩,rfl⟩

#print axioms Relay.Early.init
end Relay.Early
