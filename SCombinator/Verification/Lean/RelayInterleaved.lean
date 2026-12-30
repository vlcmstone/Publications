import RelayAcross

/- Rebuild the itineraries of RelayTiming for interleaved waves.
   Every step here is on the physical head, including skipped rows. -/
namespace Relay.Interleaved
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


#print axioms Relay.Interleaved.routeInit
#print axioms Relay.Interleaved.routeLog
#print axioms Relay.Interleaved.routeEnd
#print axioms Relay.Interleaved.routeArm
end Relay.Interleaved

/- Build an exact finite presentation equipped with a uniform
   parallel bound. Waiting cursors retain their own head itinerary. -/
namespace Relay.Interleaved
open Fibre (Live)
open Beacon (rounds outer outerPath)
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}
open Forest (Wait Pair Stage Root Side Family quiet)
open Service (Laws duo extra forkJunction)
open Canopy (Edge scanStep)

def Fresh (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) : Family n :=
  fun c i x => 3≤ar x ∧ Look.scan x=([],none) ∧ ¬Beacon.On x ∧
    ∃ y, Plan x y ∧ Outcome v p M u c i y

theorem wait (g : Fresh v p M u c i x) : Wait v p M u c i x := by
  obtain ⟨a,b,d,_,f,z⟩ := g
  exact ⟨a,b,d,_,f.path,z⟩

theorem startPair (law : Laws v) (g : Node v p M u c ids x) :
    ∃ y, Plan x y ∧ Pair (Fresh v p M u) (Fresh v p M u) c ids y := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (Cycle.image p M u)
  obtain ⟨_,_,_,f,w⟩ := Service.one law k h
  have eq : Service.add ids j=ids := ite_eq_right q
  rw [eq] at w
  obtain ⟨_,_,_,b,br,tail,rfl,both,pin,t⟩ := forkJunction law w d rfl
  have each (i : Bool) : ∃ y, Plan (br i) y ∧ Fresh v p M u (Cycle.config s r l) i y := by
    obtain ⟨_,_,_,path,g⟩ := t i
    obtain ⟨a,e,z⟩ := quiet g
    exact ⟨_,⟨_,fast path⟩,a,e,z,routeArm law s r l i g⟩
  obtain ⟨_,a,z⟩ := each false
  obtain ⟨_,d,t⟩ := each true
  have live := (Fibre.waitArm law (wait z)).up a.path
  have move := a.pair d live
  have root : Plan x _ := ⟨_,fast (Drive.comp f b)⟩
  exact ⟨_,root.trans (move.extra (live.ap _) tail),
    _,_,_,rfl,pin,both,z,t⟩


def ReadyFor (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (l : Shape) :=
  ∀ {c i x}, Fresh v p M u c i x → ∃ y, Plan x y ∧ Side v p M u l c i y

theorem two (law : Laws v) (a : ReadyFor v p M u l) (b : ReadyFor v p M u q)
    (g : Node v p M u c ids x) :
    ∃ y, Plan x y ∧ Stage v p M u l q c ids y := by
  obtain ⟨_,h,_,_,t,rfl,k,d,p₀,p₁⟩ := startPair law g
  obtain ⟨_,j,f⟩ := a p₀
  obtain ⟨_,k',w⟩ := b p₁
  have e := Fibre.waitArm law (wait p₀)
  exact ⟨_,h.trans ((j.pair k' e).extra (e.ap _) t),_,_,_,rfl,k,d,f,w⟩

theorem readyFor (law : Laws v) (l : Shape) : ReadyFor v p M u l := by
  induction l with
  | leaf => exact fun g => ⟨_,⟨_,unit _⟩,wait g⟩
  | fork l q a b =>
    intro c i x g
    obtain ⟨_,_,_,t,f,d⟩ := g
    unfold Outcome at d
    simp only [Side,Edge]
    cases z : M i c.q c.a with
    | none => rw [z] at d; exact ⟨_,f,d⟩
    | some m =>
      obtain ⟨j,w,b'⟩ := m
      rw [z] at d
      obtain ⟨_,h,k⟩ := two law a b d
      exact ⟨_,f.trans h,k⟩

theorem tree (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (l q : Shape) :
    ∃ t, Plan (Compile.machine v (Cycle.image p M u) w) t ∧ Root v p M u w l q t := by
  obtain ⟨_,h,g⟩ := routeInit law (Cycle.image p M u) w
  have z : Node v p M u (Contract.input p w) [] _ := ⟨_,Cycle.init p M u w,g⟩
  obtain ⟨_,a,b⟩ := two law (readyFor law l) (readyFor law q) z
  exact ⟨_,h.trans (a.extra (Fibre.node law z) _),_,rfl,b⟩

#print axioms Relay.Interleaved.wait
#print axioms Relay.Interleaved.startPair
#print axioms Relay.Interleaved.two
#print axioms Relay.Interleaved.readyFor
#print axioms Relay.Interleaved.tree
end Relay.Interleaved
