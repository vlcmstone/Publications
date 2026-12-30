import RelayVeilStart

/- Before the loaded core is reached, developments at any argument
   of the original head or of either intermediate head display no cut. -/
namespace Relay.SignalPath
open Bare Bare.Tree Compile Free
open Service (extra Laws)
open Blocks (Version)
open Placement (Initial)
open Contract (chain)
open Search (Bits)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {v : Version} {x y z p d : Tree}

theorem padded (g : Initial v x) (h : Markers.safe x)
    (e : Rel (args (app x (Boot.pad d)) []) (args y [])) : Look.scan y=([],none) := by
  obtain ⟨_,_,rfl,u,f⟩ := split (x:=x) (l:=[Boot.pad d]) e
  cases f with
  | cons j f =>
    cases f
    obtain ⟨_,_,rfl,o,g'⟩ := Shield.pair j
    obtain ⟨_,_,rfl,t,_⟩ := Shield.pair g'
    rw [Look.cons,Markers.stiff 0 o,Shield.fixed t]
    simp only [chain,List.foldl_nil]
    rw [Look.scan,Fibre.zeroTag]
    exact unseen g h u

def StartAt (x y : Tree) :=
  Path x y ∧ ∀ z, Path x z → Path y z ∨ Look.scan z=([],none)

theorem startAt (f : Initial v (Boot.seed p d)) (h : Markers.safe (Boot.seed p d)) :
    StartAt (Boot.seed p d) (app (app (BinaryShell.core p d) (BinaryShell.residue p d)) (Boot.pad d)) ∧
    Initial v (BinaryShell.core p d) := by
  have a : H (Boot.seed p d)=some (app (BinaryShell.seed p d) (Boot.pad d)) := rfl
  have b : H (app (BinaryShell.seed p d) (Boot.pad d))=
      some (app (BinaryShell.mid p d) (Boot.pad d)) := rfl
  have c : H (app (BinaryShell.mid p d) (Boot.pad d))=
      some (app (app (BinaryShell.core p d) (BinaryShell.residue p d)) (Boot.pad d)) := rfl
  have e : Initial v (BinaryShell.seed p d) := retainCall (h:=BinaryShell.program p)
    (y:=Boot.marker 0) (c:=BinaryShell.data d) f
  have s := Markers.closed (headStep a) h
  have w := warm p d
  have g : Initial v (app (BinaryShell.core p d) (BinaryShell.residue p d)) := w.initial s.1 e
  refine ⟨⟨.more (headStep a) (.more (headStep b) (.more (headStep c) (.nil _))),?_⟩,g.1⟩
  intro t r
  rcases Cone.splitPath r with u|⟨_,i,j⟩
  · exact .inr (unseen f h u)
  rw [a] at i;cases i
  rcases Cone.splitPath j with u|⟨_,i,j⟩
  · exact .inr (padded e s.1 u)
  rw [b] at i;cases i
  rcases Cone.splitPath j with u|⟨_,i,j⟩
  · have step : Veil.Closed (BinaryShell.seed p d) (BinaryShell.mid p d) := by
      apply automatic rfl;right;intro i e;cases e
    exact .inr (padded (step.initial s.1 e) (Markers.closed step.step s.1) u)
  · rw [c] at i;cases i;exact .inl j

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

#print axioms Relay.SignalPath.padded
#print axioms Relay.SignalPath.startAt
#print axioms Relay.SignalPath.init
end Relay.SignalPath
