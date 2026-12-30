import F50Record
import F50Divide

/- Two physical contractions separate the marker and then the two calls.
   Only the middle position is allowed to expose a waiting marker. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical
open Relay.Service (duo child)
open Relay.Early (Tour pending)
open Relay.Fresh (Level atLevel Rim)
open Relay.Occurrence (Door)
open Fixed50.Backwards (fork forkIn)
open Fixed50.Placement (Initial)
open Contract (chain)
open Growth (LargePath)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem blank {k t : Tree} {i : Bool} (f : Drive.Big k)
    (g : Front (Gate.arm i k) [] [] []) (p : Rim (Gate.arm i k) t) :
    SignalPath.Hidden [] t := by
  unfold Gate.arm at p g
  cases p with
  | @keep _ _ a b u w =>
    have e := Gate.rigid i a u
    subst a
    refine hidden g (Start.wide ?_) ?_
    · change Growth.third (app (Gate.penOf i) k) ≠ S
      have j : Growth.third (app (Gate.penOf i) k)=k := by
        apply Occurrence.thirdOp
        rfl
      rw [j]
      exact f.2
    · exact Free.preArgs _ (.cons w .nil)

def Pair (s : Rows.State) (ids : List Nat) (x : Level) :=
  ∃ (k : Tree) (d : Level), Track ids ids x d ∧ Door ids d (fun i => Gate.arm i k) ∧
    Tour ids ids (atLevel d) (duo (Gate.arm false k) (Gate.arm true k) d.2) ∧
    ∀ i, ∃ y, Track [] [] (Gate.arm i k,[]) y ∧ At rows (.run (child s i)) [] y

variable {s u : Rows.State} {x : Level} {a rest : List Line} {ids : List Nat}

theorem junction (law : Simulation.Laws) (g : At (fork::rest) (.run s) ids x)
    (d : rows=a++fork::rest) (onRow : enabled fork (.run s)=true) (out : s.out=[]) :
    Pair s ids x := by
  obtain ⟨c,z,l,b,mem,h,t⟩ := gateAt law.reads d g
  let k := ready rest z c true
  let r := Boot.tail 8 k::l
  let br := fun i => Gate.arm i k
  have big : Drive.Big k := Stacks.bret (Debris.bySnap (Safety.prog rest) mem.size).1
    (Ledger.rhs b.1 (Safety.prog rows) true)
  unfold gate Trial.carrier at h t
  rw [onRow] at h t
  let P := pen fork
  have left : LargePath 2 1 (chain (app (stamp fork P) k) l) (chain (app P k) r) :=
    Detach.pay P (Boot.marker 8) big l
  have right : LargePath 2 1 (chain (app P k) r) (duo (br false) (br true) r) :=
    Detach.pay (Gate.penOf false) (Gate.penOf true) big r
  have mid := Debris.safe left h.2.1
  have f := Debris.safe right mid
  have ok := (Clean.trace h.2.2.1 left).2
  have gg := Divide.under r (x:=app (br false) (br true)) (Clean.trace ok right).2
  have o : Detach.Both l ids s.out := h.2.2.2.1
  rw [out] at o
  have both : Detach.Both r (ids++[8]) [] :=
    ⟨.live 8 (Engine.Y (program rest) z) controller c (by decide) o.1,
      .admin _ (Stacks.extend (Well.mark 8) big).1.1 o.2⟩
  have sy : Markers.safe (app (br false) (br true)) := Detach.under r f
  have pin : Look.Hinge r ids := by
    refine ⟨_,_,rfl,?_,o⟩
    exact Markers.exactNote 8 (by decide) (Engine.Y (program rest) z) controller c (.nil _)
  have hold : Initial (app P k) :=
    retainCall (h:=P) (y:=Boot.marker 8) (c:=k) h.1
  have closed : Veil.Closed (app P k) (app (br false) (br true)) :=
    .fire (Gate.penOf false) (Gate.penOf true) k
      (.inr (Fixed50.Origin.write (.run .fork) (Divide.issue true)).2.2)
  have init := close closed (Detach.under r mid) hold
  have start (i : Bool) : Front (br i) [] [] [] := by
    cases i
    · exact ⟨init.1,sy.1,Divide.left gg,⟨.nil,.nil⟩,by simp⟩
    · exact ⟨init.2.1,sy.2.1,Divide.right gg,⟨.nil,.nil⟩,by simp⟩
  refine ⟨k,(app P k,r),t.join ?_,⟨Gate.penOf false,Gate.penOf true,k,rfl,rfl,rfl,
    both,pin,h.2.2.2.2,fun i _ e => blank (i:=i) big (start i) e⟩,?_,?_⟩
  · cases left with
    | go h₁ p₁ t₁ =>
      cases t₁
      exact markStep h h₁ p₁ (List.prefix_refl _)
  · cases right with
    | go h₂ p₂ t₂ =>
      cases t₂
      refine .go h₂ (List.prefix_refl _) ?_ (.nil _ _)
      exact pending (f:=Gate.penOf false) (g:=Gate.penOf true)
        (x:=k) pin both h.2.2.2.2 ok p₂
  · intro i
    have res : (child s i).out=[] := by unfold child; rw [Alternate.results];exact out
    have front : Front (br i) [] [] (child s i).out := by rw [res];exact start i
    have legal : allowed (Divide.issue i) (.run s)=true := Alternate.legal s i
    have entry : Front (app (writer fork.phase (Divide.issue i)) k) [] []
        (update fork (Divide.issue i) (.run s)).out := by
      rw [Divide.atChild];exact front
    obtain ⟨_,j,m⟩ := hit law.writes forkIn (Divide.member i) onRow legal mem b
      (rest:=rest) (l:=[]) entry
    rw [Divide.atChild] at m
    exact ⟨_,j,m⟩

theorem pair (law : Simulation.Laws) (g : At rows (.run s) ids x)
    (q : Rows.step s=some (8,u)) (out : s.out=[]) : Pair s ids x := by
  have w : step (.run s) = some (8,.run u) := by rw [continuation,q];rfl
  obtain ⟨a,i,t,_,_,d,f,k,_,_,tag,_⟩ := Fixed50.first w
  have eq := Integrity.unique (by rw [d];simp : i∈rows) forkIn tag.symm
  subst i
  have b : rows = ([] ++ a) ++ fork::t := d
  have r : At (a++fork::t) (.run s) ids x := d ▸ g
  obtain ⟨_,p,j⟩ := bypass law b f r
  obtain ⟨c,l,h,rest⟩ := junction law j d k out
  exact ⟨c,l,p.join h,rest⟩

#print axioms Fixed50.Screen.blank
#print axioms Fixed50.Screen.junction
#print axioms Fixed50.Screen.pair
end Fixed50.Screen
