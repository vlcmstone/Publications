import RelayFreshExtra

/- All three boot positions are strictly before the first local stop.
   The remaining ten startup steps preserve both detached journals. -/
namespace Relay.Fresh
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms spot)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r : List Tree}
open Early (Clear Later Mount Promise Patch Seek Child)
open SignalPath (Front StartAt startAt ten noNews)
open Service (extra)
open Compile

theorem initialOff (p r : Tree) (e : Path (Boot.seed p r) x) (q : Beacon.On x) :
    Path (app (app (BinaryShell.core p r) (BinaryShell.residue p r)) (Boot.pad r)) x := by
  have a : H (Boot.seed p r)=some (app (BinaryShell.seed p r) (Boot.pad r)) := rfl
  have b : H (app (BinaryShell.seed p r) (Boot.pad r))=
      some (app (BinaryShell.mid p r) (Boot.pad r)) := rfl
  have c : H (app (BinaryShell.mid p r) (Boot.pad r))=
      some (app (app (BinaryShell.core p r) (BinaryShell.residue p r)) (Boot.pad r)) := rfl
  rcases Cone.splitPath e with u|⟨_,i,j⟩
  · have f := (Beacon.transport u 2).mpr q
    change Beacon.flag ∈ [BinaryShell.data r] at f
    cases List.mem_singleton.mp f
  rw [a] at i;cases i
  rcases Cone.splitPath j with u|⟨_,i,j⟩
  · have f := (Beacon.transport u 2).mpr q
    change Beacon.flag ∈ [BinaryShell.data r,Boot.pad r] at f
    rcases List.mem_cons.mp f with f|f
    · cases f
    · cases List.mem_singleton.mp f
  rw [b] at i;cases i
  rcases Cone.splitPath j with u|⟨_,i,j⟩
  · have f := (Beacon.transport u 2).mpr q
    change Beacon.flag ∈ [BinaryShell.firstArg p r,Boot.pad r] at f
    rcases List.mem_cons.mp f with f|f
    · cases f
    · cases List.mem_singleton.mp f
  rw [c] at i;cases i;exact j

theorem init (law : Laws v) (r w : Bits) :
    ∃ b y, Cut (machine v r w) (chain b (extra v r w)) ∧
      Markers.safe (chain b (extra v r w)) ∧ Path b (atLevel y) ∧ Cut b (atLevel y) ∧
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
  have before : Cut (machine v r w) (chain (BinaryShell.core p d) (extra v r w)) := by
    intro x h z
    rcases boot'.2 _ h with e|e
    · exact e
    · have off : Beacon.On x := Classical.byContradiction (fun g => z ⟨congrArg Prod.snd e,g⟩)
      rw [eq] at h
      exact initialOff p d h off
  have s := Detach.under _ (Markers.Guard.physical v r w boot'.1)
  have f : Front v (BinaryShell.core p d) [] [] [] :=
    ⟨c,s,(Fabric.valid v r w).2,⟨.nil,.nil⟩,by simp⟩
  obtain ⟨q,a⟩ := noNews f (ten p d)
  obtain ⟨l,h,g⟩ := Fresh.initial v r w
  obtain ⟨u,t⟩ := Layers.history law.start law.next h
  obtain ⟨j,n⟩ := Fabric.loaded v r w
  have k : Markers.safe (chain (app p (Start.request (Start.bank v r w))) (Start.waste p d)) :=
    a.2.1
  exact ⟨_,(app p (Start.request (Start.bank v r w)),Start.waste p d),before,
    Markers.Guard.physical v r w boot'.1,q.path,cutSteps f (ten p d),_,_,⟨l,u,t,g⟩,⟨Veil.under (Start.waste p d) a.1,k,a.2.2.1,
    ⟨Service.silentList (Service.plainWaste p d) (Debris.fields k),
      Start.quiet p d (Fabric.compiled v Rows.rows) j n⟩,by simp⟩,rfl⟩


theorem root (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) :
    Guide v p M u (Contract.input p w) (machine v (Cycle.image p M u) w) := by
  obtain ⟨_,x,h,d,f,t,k⟩ := init law (Cycle.image p M u) w
  have g : Node v p M u (Contract.input p w) [] x := ⟨_,Cycle.init p M u w,k⟩
  exact (((g.guide law).before t).extra ((SignalPath.nodeLive law g.old).up f) d).before h

#print axioms Relay.Fresh.initialOff
#print axioms Relay.Fresh.init
#print axioms Relay.Fresh.root
end Relay.Fresh
