import RelayPlan

/- Strengthen the path witnesses of Service.launch and Canopy.descend.
   Every step here is on the physical head, including skipped rows. -/
namespace Relay.Schedule
open Canopy
open Contract (chain)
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


theorem routeInit (law : Laws v) (r w : List Bool) :
    ∃ y, Plan (machine v r w) (chain y (extra v r w)) ∧ At v rows (Local.initial r w) [] y := by
  let p := controller v
  let d := Blocks.body v (store v r) w
  let suf := extra v r w
  have eq : machine v r w=Boot.seed p d := by unfold machine Compile.data;rw [Compile.concat];rfl
  have boot : Plan (machine v r w) (chain (BinaryShell.core p d) suf) := by
    rw [eq]
    have f := head (x:=Boot.seed p d) (y:=app (BinaryShell.seed p d) (Boot.pad d)) rfl
    have g := head (x:=app (BinaryShell.seed p d) (Boot.pad d)) (y:=app (BinaryShell.mid p d) (Boot.pad d)) rfl
    exact ⟨_,(f.follow g).follow (head rfl)⟩
  have good := Detach.under suf (Markers.Guard.physical v r w boot.path)
  have f := Start.ten p d
  have k := Debris.safe f good
  obtain ⟨l,h,g⟩ := Debris.initial v r w
  obtain ⟨u,t⟩ := Layers.history law.start law.next h
  obtain ⟨j,n⟩ := Fabric.loaded v r w
  exact ⟨_,boot.trans ⟨_,fast (Drive.append f suf)⟩,_,_,⟨l,u,t,g⟩,
    ⟨silentList (plainWaste p d) (Debris.fields k),
      Start.quiet p d (Fabric.compiled v rows) j n⟩,k,rfl⟩


theorem routeLog {s t : Rows.State} (law : Laws v) (g : At v rows s [] x)
    (e : Events.Trace s ids t) :
    ∃ y, Plan x y ∧ At v rows t ids y := by
  obtain ⟨_,f,rfl⟩ := e
  obtain ⟨_,_,_,h,k⟩ := Service.logPath law f g
  exact ⟨_,⟨_,fast h⟩,k⟩

theorem routeEnd {s : Rows.State} (law : Laws v) (g : At v rows s [] x) (q : s.pc = .stop) :
    ∃ y, Plan x y ∧ Done v s.out y := by
  have a : rows = ([] ++ rows) ++ [] := by simp
  have h : At v (rows++[]) s [] x := by simpa using g
  obtain ⟨_,_,f,z,l,_,r,_,rfl⟩ := bypass law a (Rows.stopDisabled q) h
  exact ⟨_,⟨_,fast f⟩,⟨_,_,rfl,r⟩,(finish (s:=s) (z:=z) (v:=v) r).2⟩

theorem routeArm (law : Laws v) (s : Fin n) (r l : Bits) (i : Bool)
    (g : At v rows (child (before (scan p s r l (image p M u))) i) [] x) :
    ∃ y, Plan x y ∧ Outcome v p M u (config s r l) i y := by
  rw [opened] at g
  obtain ⟨y,z,h,q⟩ := ROM.locate p s M (Tape.top r) i u
  unfold Outcome
  change ∃ t, Plan x t ∧ (match M i s (Tape.top r) with
    | none => Done v (Cycle.result (config s r l)) t
    | some (a,b,d) => Node v p M u (Tape.move (config s r l) a b d) (packet p a b d) t)
  cases e : M i s (Tape.top r) with
  | none =>
    rw [e,ROM.record] at q
    obtain ⟨t,z'⟩ := Events.absent r y l z
    have path := Events.Trace.join (Events.locate r l q) z'
    obtain ⟨_,f,k⟩ := routeLog law g path
    obtain ⟨_,w,j⟩ := routeEnd law k rfl
    have eq : Cycle.result (config s r l) = LogProof.readTape r := by cases r <;> rfl
    rw [eq]
    exact ⟨_,f.trans w,j⟩
  | some a =>
    obtain ⟨a,b,d⟩ := a
    rw [e,ROM.record] at q h
    have move := Events.advance b d (little (rename p a).val).reverse y r l z
    rw [List.reverse_reverse,List.append_assoc,← h] at move
    have path := Events.Trace.join (Events.locate r l q) move
    obtain ⟨_,f,k⟩ := routeLog law g path
    exact ⟨_,f,_,⟨a,Decision.newR b d r l,Decision.newL b d l,
      (Cycle.effect s a r l b d).symm,rfl⟩,k⟩


#print axioms Relay.Schedule.routeInit
#print axioms Relay.Schedule.routeLog
#print axioms Relay.Schedule.routeEnd
#print axioms Relay.Schedule.routeArm
end Relay.Schedule
