import F50Simulation
import RelayTotal

/- Standard Mathlib.Partrec on words. All constants, including the
   physical contexts and detector, precede the choice of f. The only
   simulation obligations here are the reads and writes in Laws.
   F50Result applies the checked grid. The converse needs no laws. -/
namespace Fixed50.Result
open Bare Relay Physical
open Relay.JointGraph (Both)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem tapeOfLaws (laws : Simulation.Laws) {n} (q : Fin n) (M : ROM.Machine n) (z : Word)
    {R : Word → Prop} (d : ∀ w, LogProof.Result (M false) (Contract.input q z) w ↔ R w) :
    Both (atInput q M z) R := by
  have eq : LogProof.Result (M false) (Contract.input q z) = R :=
    funext (fun w => propext (d w))
  rw [← eq]
  have s := Simulation.source laws q M z
  refine ⟨s,fun y => ?_⟩
  obtain ⟨h,l,e,g⟩ := BinaryLift.functional s y
  obtain ⟨a,b,c⟩ := BinaryLift.first s y
  exact ⟨h,l,e,g,a,b,c,BinaryLift.eventual s y,BinaryLift.parallel s y⟩

def tree (p x : Word) := seed (channel p (Standard.input x))
def literal (f : Word →. Word) (x w : Word) := ∃ y, y ∈ f x ∧ w=LinearBridge.literal y
def Graph (p : Word) (f : Word →. Word) :=
  ∀ x w, Beacon.Answer orbit (tree p x) w ↔ literal f x w
def Universal (f : Word →. Word) :=
  ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ x,
    Both (tree (file q (Blocks.twin T)) x) (literal f x)

theorem prim (p : Word) : Primrec (fun x => Syntax.code (tree p x)) := by
  have g : Primrec (fun x => channel p (Standard.input x)) :=
    Primrec.list_append.comp (.const (Input.raw p))
      (Primrec.list_cons.comp (.const false) (Input.primRaw.comp LinearBridge.primLiteral))
  exact Physical.encoder.comp g

/-- Search needs only a fixed bit string p, even if it is not a valid table. -/
theorem reverse {f : Word →. Word} {p : Word} (g : Graph p f) : Partrec f := by
  apply Syntax.decoded (tree p) Standard.out (prim p).to_comp Standard.outPrim.to_comp
  intro x y
  constructor
  · intro j
    exact ⟨_,(g x _).mpr ⟨y,j,rfl⟩,Standard.recoverWord y⟩
  · rintro ⟨w,j,rfl⟩
    obtain ⟨z,k,rfl⟩ := (g x w).mp j
    rw [Standard.recoverWord]
    exact k

theorem forwardOfLaws (laws : Simulation.Laws) {f : Word →. Word} (h : Partrec f) : Universal f := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
  refine ⟨n+n,PostBridge.compile M,PostBridge.base q,fun x => ?_⟩
  exact tapeOfLaws laws (PostBridge.base q) (Blocks.twin (PostBridge.compile M)) (Standard.input x)
    (R:=literal f x) (fun w => (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w))

theorem equivalenceOfLaws (laws : Simulation.Laws) (f : Word →. Word) : Partrec f ↔ Universal f := by
  refine ⟨forwardOfLaws laws,?_⟩
  rintro ⟨n,T,q,h⟩
  exact reverse (p:=file q (Blocks.twin T)) (fun x w => ((h x).2 w).1.symm)

theorem graphOfLaws (laws : Simulation.Laws) (f : Word →. Word) : Partrec f ↔ ∃ p, Graph p f := by
  constructor
  · intro a
    obtain ⟨n,T,q,h⟩ := forwardOfLaws laws a
    exact ⟨file q (Blocks.twin T),fun x w => ((h x).2 w).1.symm⟩
  · rintro ⟨_,h⟩
    exact reverse h

theorem growth {p x : Word} {f : Word →. Word} (h : Both (tree p x) (literal f x)) (i : Nat) :
    ∃ t u, orbit (tree p x) i = some t ∧ LeftmostH.iter (tree p x) i = some t ∧
      H t = some u ∧ LeftmostH.L t = some u ∧
      Growth.leaves u - Growth.leaves t = Growth.leaves (Growth.third t) - 1 :=
  Total.evolve h i

theorem divergence {p x : Word} {f : Word →. Word} (h : Both (tree p x) (literal f x))
    (d : ¬∃ y, y ∈ f x) :
    (∀ z, Free.Path (tree p x) z → ¬Beacon.On z ∧ ¬BareEvent.flat z) ∧
    ∀ i, ∃ t u, orbit (tree p x) i = some t ∧ LeftmostH.iter (tree p x) i = some t ∧
      H t = some u ∧ LeftmostH.L t = some u ∧ Growth.leaves t < Growth.leaves u ∧ ¬Beacon.On t := by
  have e : ¬∃ w, literal f x w := fun ⟨_,y,k,_⟩ => d ⟨y,k⟩
  exact ⟨(JointGraph.silent h e).2,Total.growing h e⟩

end
#print axioms Fixed50.Result.tapeOfLaws
#print axioms Fixed50.Result.prim
#print axioms Fixed50.Result.reverse
#print axioms Fixed50.Result.forwardOfLaws
#print axioms Fixed50.Result.equivalenceOfLaws
#print axioms Fixed50.Result.graphOfLaws
#print axioms Fixed50.Result.growth
#print axioms Fixed50.Result.divergence
end Fixed50.Result
