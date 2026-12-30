import RelayCharacter
import RelayContext
import RelayResidual

/- A small top-level proof with explicit arguments for the two large grids.
   No assumed simulation, clock, output law or reader in this interface. -/
namespace Relay.Assembly
open Bare Compile
open Syntax (Bits code)
open Blocks (Version fee)
open Numeric (sync)
open Parity (encoded)
open Character (Graph output)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def seed (v : Version) {n : Nat} (T : Tape.TM n) (q : Fin n) (x : Bits) :=
  machine v (rom T q) (Standard.input x)
theorem expansion (v : Version) {n : Nat} (T : Tape.TM n) (q : Fin n) (x : Bits) :
    seed v T q x = Transfer.tree v (layout v n T q) x := (exactSeed v n T q _).symm
theorem literal (v : Version) {n : Nat} (T : Tape.TM n) (q : Fin n) :
    Primrec (fun x => code (seed v T q x)) ∧ ∀ x,
      let c := layout v n T q
      seed v T q x = Context.fill (Context.jacket v c) (Context.place v x c.bottom) ∧
      SizeH.nodes (seed v T q x) =
        SizeH.nodes (Blocks.seed v c []) + fee v * (26 * (x.length + 2)) := by
  refine ⟨(Transfer.treePrim v (layout v n T q)).of_eq
    (fun x => congrArg Syntax.code (expansion v T q x).symm),fun x => ?_⟩
  rw [expansion]
  exact ⟨(Context.full _ _ _).symm,Transfer.size _ _ _⟩

def exactTime (f : Bits →. Bits) (x : Bits) (a : Tree) :=
  (∀ y, y ∈ f x → ∃ j t, orbit a j=some t ∧ LeftmostH.iter a j=some t ∧
      BareEvent.flat t ∧ Beacon.On t ∧ Interfaces.stream t=LinearBridge.literal y ∧
      (∀ i, i<j → 3 ∉ Stream.read a i) ∧ (∀ i, j≤i → Stream.read a i=Character.output y) ∧
      Residual.Uniform a (LinearBridge.literal y) j ∧
      (∀ k, Residual.Uniform a (LinearBridge.literal y) k → j≤k)) ∧
  ((¬∃ y, y ∈ f x) → (∀ i, 3 ∉ Stream.read a i) ∧
    ∀ z, Free.Path a z → ¬Beacon.On z ∧ ¬BareEvent.flat z)

theorem timing (f : Bits →. Bits) (x : Bits) (a : Tree)
    (b : JointGraph.Both a (encoded f x)) (g : sync a (encoded f x)) :
    exactTime f x a := by
  constructor
  · intro y d
    have r : encoded f x (LinearBridge.literal y) := ⟨y,d,rfl⟩
    obtain ⟨j,t,o,l,p,e,w,k,s⟩ := Parity.matched b g r
    obtain ⟨m,⟨u,h⟩,q,fine,_⟩ := Residual.sharp b g r
    have eq : j=m := by
      rcases Nat.lt_trichotomy j m with v|v|v
      · exact (u j v (show 3 ∈ Numeric.observe a j from by
          have z : 3 ∈ Pace.pay (Numeric.observe a j) := by rw [s j (Nat.le_refl _)]; simp
          exact (List.mem_filter.mp z).1)).elim
      · exact v
      · exact (k m v (show 3 ∈ Numeric.observe a m from by
          have z : 3 ∈ Pace.pay (Numeric.observe a m) := by rw [h m (Nat.le_refl _)]; simp
          exact (List.mem_filter.mp z).1)).elim
    subst m
    refine ⟨j,t,o,l,p,e,w,fun i v z => k i v ((Stream.commit _ _).mp z),?_,q,fine⟩
    intro i v
    rw [Stream.response,s i v,Stream.exactWord]
    rfl
  · intro no
    have neg : ¬∃ w, encoded f x w := fun ⟨_,y,d,_⟩ => no ⟨y,d⟩
    exact ⟨fun i z => g.2.2.2 neg i ((Stream.commit _ _).mp z),(JointGraph.silent b neg).2⟩

def Strong (f : Bits →. Bits) :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), ∀ v : Version,
    Graph (seed v T q) f ∧ ∀ x,
      let a := seed v T q x
      JointGraph.Both a (encoded f x) ∧ sync a (encoded f x) ∧ exactTime f x a
def Physical (f : Bits →. Bits) :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), ∀ v : Version, Graph (seed v T q) f
def Uniform (f : Bits →. Bits) :=
  ∃ s : Bits → Tree, Computable (fun x => code (s x)) ∧ Graph s f
def Claim := ∀ f : Bits →. Bits,
  (Partrec f ↔ Strong f) ∧ (Partrec f ↔ Physical f) ∧ (Partrec f ↔ Uniform f)

theorem tape (v : Version) (r : Bank.Reads v) {n : Nat} (T : Tape.TM n) (q : Fin n)
    (x : Bits) {R : Bits → Prop} (d : ∀ w, LogProof.Result T (Contract.input q x) w ↔ R w) :
    JointGraph.Both (machine v (rom T q) x) R ∧ sync (machine v (rom T q) x) R := by
  have eq : LogProof.Result T (Contract.input q x) = R := funext (fun w => propext (d w))
  refine ⟨?_,Numeric.tape v r (Root.writers v) T q x d⟩
  rw [← eq]
  refine ⟨?_,Root.graph r T q x⟩
  rw [← exactSeed v n T q x]
  exact Transfer.seeded (Root.simulates r) _ _ _ _

theorem forward (r : ∀ v, Bank.Reads v) (f : Bits →. Bits) (h : Partrec f) : Strong f := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
  let T := PostBridge.compile M
  let p := PostBridge.base q
  refine ⟨n+n,T,p,fun v => ?_⟩
  have a (x : Bits) : JointGraph.Both (seed v T p x) (encoded f x) ∧
      sync (seed v T p x) (encoded f x) :=
    tape v (r v) T p (Standard.input x) (fun w =>
      (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w))
  exact ⟨fun x => Stream.decoded (a x).2,
         fun x => ⟨(a x).1,(a x).2,timing f x _ (a x).1 (a x).2⟩⟩

theorem assemble (wide : Layers.Finite .relay) (short : Layers.Finite .balanced) : Claim := by
  have grids : ∀ v, Layers.Finite v := by
    intro v
    cases v
    · exact wide
    · exact short
  intro f
  have a := forward (fun v => Layers.reads (Grid.Init.init v) (grids v)) f
  have b : Strong f → Physical f := by
    rintro ⟨n,T,q,u⟩
    exact ⟨n,T,q,fun v => (u v).1⟩
  have c : Physical f → Uniform f := by
    rintro ⟨n,T,q,u⟩
    exact ⟨seed .relay T q,(literal .relay T q).1.to_comp,u .relay⟩
  have d : Uniform f → Partrec f := by
    rintro ⟨s,e,g⟩
    exact Character.converse s e g
  exact ⟨⟨a,fun z => d (c (b z))⟩,⟨fun h => b (a h),fun z => d (c z)⟩,
    ⟨fun h => c (b (a h)),d⟩⟩

#print axioms Relay.Assembly.literal
#print axioms Relay.Assembly.timing
#print axioms Relay.Assembly.tape
#print axioms Relay.Assembly.forward
#print axioms Relay.Assembly.assemble
end Relay.Assembly
