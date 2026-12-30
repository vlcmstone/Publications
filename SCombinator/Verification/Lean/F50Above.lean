import F50ProjectRoot
import F50Coherent
import F50Addresses
import F50Spatial
import F50Unified

/- Local consequences at the same reduct. This layer alone joins A2
   and A3. The functional criterion imports neither construction. -/
namespace Fixed50.Conclusion
open Bare Relay Free Physical
open LeftmostH (Step)
open Relay.Early (Seek Patch)
open Relay.Look (arms scan Label)
open Relay.Question (DFA found)
open Relay.Interleaved (Across)
open Relay.InnerAudit (Through)
open Relay.Canopy (Shape)
open Relay.Forest (has Includes)
open Relay.Ladder (Add)
open Fixed50.Cube (Layout Mask idle Cost Incl gap publish)
open Fixed50.View (W V target)
open Fixed50.FrontierProof (Eligible Answers domain restrict MapAt)
open Fixed50.PhysicalUnion (Colors Independent applyAt New)
open Fixed50.Residue (one)
open Fixed50.SectionProof (Allowed)
open Fixed50.Projection (Log Walk reaches atRoot)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

structure Above {n : Nat} (p : Fin n) (M : ROM.Machine n) (z : Word) (x : Tree) : Prop where
  observed : Unified.Observed p M z x
  query : ∀ (m : Nat) (Q : DFA n m) (g : 0<n), Column.Recognized (Queries.accepts Q g) ∧
    (Queries.accepts Q g x=true ↔ found Q Q.start (W n x)) ∧
    (found Q Q.start (target p M z) ↔ ∃ t, Path x t ∧ Queries.accepts Q g t=true) ∧
    (found Q Q.start (target p M z) ↔ ∃ k, ∀ j ≥ k, ∀ t, Across j x t → Queries.accepts Q g t=true)
  localized : ∀ s, W n x s=Radius.reader (ROM.zero p) s (Contract.input (ROM.zero p) z)
      (Radius.inspect x)
  batch : ∀ C : Colors, Independent x C → ∀ (m : Mask) (s : Word) (e : Label n),
    W n (applyAt x C m) s=some e ↔ W n x s=some e ∨
      ∃ (a : Word) (i : Nat), C a=some i ∧ m i=true ∧
        W n (applyAt x C (one i)) s=some e
  atomic : ∀ y, Step x y → ∀ s t, New n x y s → New n x y t → s=t
  vertices : ∀ J : List Word, J.Nodup → (∀ s ∈ J, Eligible (W n x) s) →
    ∃ (d : List Nat) (f : Mask → Tree) (vs : List Tree),
      d.Perm (List.range J.length) ∧ Layout d x f ∧ Answers p M z x J f ∧
      vs.length=2^J.length ∧ vs.Nodup ∧ (∀ y, y ∈ vs ↔ ∃ m, f m=y) ∧
      (∀ y ∈ vs, Path x y) ∧
      (∀ y, Path x y → Path y (f idle) → W n y=W n x) ∧
      (∀ a b, Path (f a) (f b) ↔ Incl d a b) ∧
      (∀ a b, Incl d a b → Cost (gap d a b) (f a) (f b) ∧
        ∀ k, Cost k (f a) (f b) → gap d a b ≤ k) ∧
      (∀ (a : Mask) (t : List Nat), t.Nodup → (∀ i ∈ t, i ∈ d ∧ a i=false) →
        Cost t.length (f a) (f (publish t a)))
  coherent : ∃ F : Shape → Tree,
      (∀ L, Includes (domain n x) (has L) →
        Path x (F L) ∧ Patch (F L) (F L) ∧
        W n (F L)=V n (F L) ∧ V n (F L)=restrict p M z (has L)) ∧
      (∀ L R, Includes (has L) (has R) → Path (F L) (F R)) ∧
      (∀ L R, Allowed p M z x L → Allowed p M z x R →
        (Path (F L) (F R) ↔ Includes (has L) (has R))) ∧
      (∀ L R s, Allowed p M z x L → Allowed p M z x R → Add s L R →
        ∃ b, Step (F L) b ∧ Path b (F R) ∧
          ∀ y, Path b y → Path y (F R) → V n y=V n (F R) ∧ W n y=V n (F R))
  itinerary : ∀ l t, Walk x l t →
    ∃ J, Log n x l t J ∧ J.Nodup ∧ J.length≤l.length ∧
      (∀ s, s ∈ J ↔ New n x t s) ∧
      (∀ K, Log n x l t K → K=J) ∧
      (∀ k b K, Log n x k b K → W n b=W n t → K.Perm J) ∧
      (∀ j b, Cube.Cost j x b → W n b=W n t → J.length≤j) ∧
      Focus.Schedule (Numbering.normalized p M) (W n x) J (W n t) ∧
      ∃ y, FrontierProof.Ordered n x J y ∧ W n y=W n t ∧ V n y=W n t
  future : ∀ J U, reaches n x J U ↔ Focus.Schedule (Numbering.normalized p M) (W n x) J U

theorem above {n : Nat} {p : Fin n} {M : ROM.Machine n} {z : Word} {x : Tree}
    (h : Path (atInput p M z) x) : Above p M z x := by
  refine ⟨Unified.observe h,?_,?_,fun _ c m s e => PhysicalUnion.physical_union h c m s e,
    fun _ f _ _ a b => PhysicalUnion.atomic_W h f a b,
    fun _ d v => FrontierProof.hypercube h d v,SectionProof.prefix_section h,
    fun _ _ k => Projection.normalize h k,fun _ _ => (Projection.languages h).symm⟩
  · intro m Q g
    have r := Screen.regular Q g h
    exact ⟨r.1,r.2.1,(Spatial.reach Q g h).2⟩
  · let Q : DFA n 1 := ⟨⟨0,by decide⟩,fun d _ => d,fun _ _ _ => false⟩
    exact (Screen.regular Q (Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt) h).2.2

end

#print axioms Fixed50.Conclusion.above
end Fixed50.Conclusion
