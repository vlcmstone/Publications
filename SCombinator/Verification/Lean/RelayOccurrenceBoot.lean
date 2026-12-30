import RelayOccurrencePad
import RelayFreshBoot

/- The first thirteen contractions are treated as a single short
   segment. Both fields of the boot shell stay in the suffix. -/
/- Specialization of RelayRadiusBoot to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Bare Bare.Tree Free Contract
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms)
open Fresh (Level atLevel Develop Rim Cut)
open Early (Clear Opened Mount Seek Good)
open Tagged (Restart)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids js : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r s : List Tree} {P : Tree → Prop}

open SignalPath (Front StartAt startAt ten noNews)
open Service (extra)
open Compile

theorem init (law : Laws v) (r w : Bits) :
    ∃ b y, Cut (machine v r w) (chain b (extra v r w)) ∧
      Markers.safe (chain b (extra v r w)) ∧ orbit (machine v r w) 3=some (chain b (extra v r w)) ∧ orbit b 10=some (atLevel y) ∧ Cut b (atLevel y) ∧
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
      exact Fresh.initialOff p d h off
  have s := Detach.under _ (Markers.Guard.physical v r w boot'.1)
  have f : Front v (BinaryShell.core p d) [] [] [] :=
    ⟨c,s,(Fabric.valid v r w).2,⟨.nil,.nil⟩,by simp⟩
  obtain ⟨_,a⟩ := noNews f (ten p d)
  obtain ⟨l,h,g⟩ := Occurrence.initial v r w
  obtain ⟨u,t⟩ := Layers.history law.start law.next h
  obtain ⟨j,n⟩ := Fabric.loaded v r w
  have k : Markers.safe (chain (app p (Start.request (Start.bank v r w))) (Start.waste p d)) :=
    a.2.1
  exact ⟨_,(app p (Start.request (Start.bank v r w)),Start.waste p d),before,
    Markers.Guard.physical v r w boot'.1,(by rw [eq];rfl),Fresh.concrete (ten p d),
    Fresh.cutSteps f (ten p d),_,_,⟨l,u,t,g⟩,⟨Veil.under (Start.waste p d) a.1,k,a.2.2.1,
    ⟨Service.silentList (Service.plainWaste p d) (Debris.fields k),
      Start.quiet p d (Fabric.compiled v Rows.rows) j n⟩,by simp⟩,rfl⟩


theorem carryCut {j : Tree} {o : Bits} (h : Cut x y) (e : Live x)
    (g : Markers.safe (chain j (extra v o w))) :
    Cut (chain x (extra v o w)) (chain y (extra v o w)) := by
  intro z f k
  obtain ⟨y,r,rfl,t,l⟩ := Fibre.separate e f
  have q : ¬ Clear y := fun d =>
    k ⟨by rw [Fibre.skipBoot _ _ _ g l];exact d.1,fun j => d.2 (Fresh.offExtra l j)⟩
  exact Free.under (h _ t q) l

theorem root (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) :
    Region (Offspring v p M u) (machine v (Cycle.image p M u) w) := by
  obtain ⟨b,t,h,d,e,f,g,k⟩ := init law (Cycle.image p M u) w
  have a : Node v p M u (Contract.input p w) [] t := ⟨_,Cycle.init p M u w,k⟩
  have active := (a.stage law).region.live.up (Free.path f)
  have cut := h.join (carryCut g active d)
  let r := extra v (Cycle.image p M u) w
  have o := (Intact.addition e 10).trans (Intact.more f r)
  unfold atLevel at cut o
  rw [Growth.cat] at cut o
  exact ((a.stage law).pad d).pull cut (Tagged.short o (by decide))
    ((active.extra _).up (Free.path e))

#print axioms Relay.Occurrence.init
#print axioms Relay.Occurrence.carryCut
#print axioms Relay.Occurrence.root
end Relay.Occurrence
