import RelayPromise

/- The original two extra fields, then the three boot steps, are
   accounted for outside the active computation. -/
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

open SignalPath (Front At StartAt startAt ten retainCall unseen padded automatic)
open Compile
variable {o : Bits} {j : Tree}

theorem wrap (e : Uniform x) (g : Markers.safe (chain j (extra v o w))) :
    Uniform (chain x (extra v o w)) := by
  rcases e with e|e
  · left
    intro y f
    obtain ⟨_,_,rfl,u,d⟩ := SignalPath.split f
    rw [Fibre.skipBoot _ _ _ g d]
    exact e _ u
  · right
    intro y f
    obtain ⟨_,_,rfl,u,d⟩ := SignalPath.split f
    unfold Three
    rw [Fibre.skipBoot _ _ _ g d]
    exact e _ u

theorem Tour.extraPromise (e : Tour ids js x y) (f : Markers.safe (chain j (extra v o w)))
    (g : Promise P (chain y (extra v o w))) : Promise P (chain x (extra v o w)) := by
  induction e with
  | nil => exact g
  | go h _ t _ ih =>
    exact Promise.before (Growth.delta h _).1 (wrap t.uniform f) (ih g)

theorem loaded (law : Laws v) (g : Node v p M u c ids x)
    (safe : Markers.safe (chain j (extra v o w))) :
    Promise (Child v p M u) (chain x (extra v o w)) := by
  obtain ⟨br,r,f,o',s,t⟩ := focus law g
  have m : Mount (chain (duo (br false) (br true) r) (extra v o w))
      (br false) (br true) (r++extra v o w) := by
    refine ⟨Growth.cat _ _ _,SignalPath.armLive law (t false).old,?_⟩
    intro l d a b
    obtain ⟨_,_,rfl,h,k⟩ := SignalPath.strip d
    unfold duo
    rw [← Growth.cat,Fibre.skipBoot _ _ _ safe k,Fibre.skipBoot _ _ _ safe (same _)]
    exact (Fibre.held (SignalPath.noEight g) s o' h a b).trans
      (by rw [show scan (chain (app (br false) (br true)) r)=(ids,some (app (br false) (br true)))
        from Look.fork s (SignalPath.noEight g)])
  apply f.1.extraPromise safe
  refine ⟨allReady (fun _ h => .inr (.inl (m.stays _ h))),?_⟩
  intro y h a b e
  obtain ⟨d,j,l,k,i,q,_⟩ := m.down h
  rw [k.read] at e
  cases e
  exact ⟨_,k,⟨c,false,_,t false,i⟩,c,true,_,t true,q⟩

theorem beginning (law : Laws v) (r w : Bits) :
    ∃ b y, (∀ Q, Promise Q (chain b (extra v r w)) → Promise Q (machine v r w)) ∧
      Markers.safe (chain b (extra v r w)) ∧ Tour [] [] b y ∧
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
  have rise : ∀ Q, Promise Q (chain (BinaryShell.core p d) (extra v r w)) →
      Promise Q (machine v r w) := by
    intro Q ans
    rw [eq]
    have a : H (Boot.seed p d)=some (app (BinaryShell.seed p d) (Boot.pad d)) := rfl
    have b : H (app (BinaryShell.seed p d) (Boot.pad d))=
        some (app (BinaryShell.mid p d) (Boot.pad d)) := rfl
    have c : H (app (BinaryShell.mid p d) (Boot.pad d))=
        some (app (app (BinaryShell.core p d) (BinaryShell.residue p d)) (Boot.pad d)) := rfl
    have e : Placement.Initial v (BinaryShell.seed p d) := retainCall (h:=BinaryShell.program p)
      (y:=Boot.marker 0) (c:=BinaryShell.data d) h
    have z := Markers.closed (headStep a) g
    have step : Veil.Closed (BinaryShell.seed p d) (BinaryShell.mid p d) := by
      apply automatic rfl;right;intro i e;cases e
    apply Promise.before a (.inl (fun _ u => congrArg Prod.snd (unseen h g u)))
    apply Promise.before b (.inl (fun _ u => congrArg Prod.snd (padded e z.1 u)))
    exact Promise.before c (.inl (fun _ u => congrArg Prod.snd
      (padded (step.initial z.1 e) (Markers.closed step.step z.1) u))) ans
  obtain ⟨q,a⟩ := noNews f (ten p d)
  obtain ⟨l,h,g⟩ := Veil.initial v r w
  obtain ⟨u,t⟩ := Layers.history law.start law.next h
  obtain ⟨j,n⟩ := Fabric.loaded v r w
  have k : Markers.safe (chain (app p (Start.request (Start.bank v r w))) (Start.waste p d)) :=
    a.2.1
  exact ⟨_,_,rise,Markers.Guard.physical v r w boot'.1,q,_,_,⟨l,u,t,g⟩,⟨Veil.under (Start.waste p d) a.1,k,a.2.2.1,
    ⟨Service.silentList (Service.plainWaste p d) (Debris.fields k),
      Start.quiet p d (Fabric.compiled v Rows.rows) j n⟩,by simp⟩,rfl⟩

theorem global (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) :
    Promise (Child v p M u) (machine v (Cycle.image p M u) w) := by
  obtain ⟨_,x,h,d,f,t⟩ := beginning law (Cycle.image p M u) w
  have g : Node v p M u (Contract.input p w) [] x := ⟨_,Cycle.init p M u w,t⟩
  exact h _ (f.extraPromise d (loaded law g d))

#print axioms Relay.Early.wrap
#print axioms Relay.Early.Tour.extraPromise
#print axioms Relay.Early.loaded
#print axioms Relay.Early.beginning
#print axioms Relay.Early.global
end Relay.Early
