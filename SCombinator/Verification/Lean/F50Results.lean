import F50Final
import F50ReplayFacts
import F50PatternClock
import F50PatternPrior
import F50OffsetAudit
import F50GuardLimit
import F50LiveSample

/- One export for the main proof and its independent consequences.
   All the new proofs use the same physical law. -/
namespace Fixed50
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (frame interpreter encodeAt)
open Fixed50.WordRoot (Program)
open Fixed50.Result (tree)
open Fixed50.Compact (Chosen Reports Device AtDate)
open Fixed50.ExactDecoders (early complete)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def AnswersAt (a : Tree) (f : Word →. Word) (x : Word) : Prop :=
  Observable.Computes a f x ∧
  (∀ w t, Measured.Record a w t → ∀ d : Device, Chosen d →
    ∀ y, d w=Character.output y ↔ Nine.reply t=some y) ∧
  (∀ y, y ∈ f x → ∃! j, AtDate early a y j ∧ AtDate complete a y j)

theorem Universality :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x,
        AnswersAt (tree p (frame c x)) f x) ∧
      ∀ d : Device, Chosen d → ∀ f : Word →. Word, Partrec f ↔
        ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports d (tree p (frame c x)) y := by
  obtain ⟨_,n,T,q,_,_,s,h,_,_,one,_,_,both⟩ := Final
  refine ⟨n,T,q,s,h,?_,one.2.2.2.2.1⟩
  intro f
  constructor
  · intro r
    obtain ⟨c,g⟩ := (both f).mp r
    refine ⟨c,fun x => ?_⟩
    have a := (g x).full
    have b := a.full.full
    exact ⟨b.indexed.computes,fun _ _ z _ k _ => Compact.point b.readers.common k z,a.agree⟩
  · rintro ⟨c,g⟩
    apply (one.2.2.2.2.1 early (Or.inl rfl) f).mpr
    refine ⟨c,?_⟩
    intro x y
    have u := (g x).1
    refine (u.finiteState y).trans ?_
    constructor
    · rintro ⟨k,e⟩
      obtain ⟨t,t0⟩ := Measured.upto (tree (file q (Blocks.twin T)) (frame c x)) k
      refine ⟨_,_,t0,?_⟩
      rw [early,FastPhase.reference,Observable.parities u.active]
      exact e
    · rintro ⟨w,t,z,e⟩
      obtain ⟨_,k⟩ := Measured.exactRecord z
      refine ⟨w.length,?_⟩
      rw [Observable.parities u.active] at k
      rw [k]
      rw [early,FastPhase.reference] at e
      exact e

theorem AllTables : Certification.Multiway := Certification.network Reserves.laws

theorem LiteralBoundary : Offset.Domain ∧ Offset.Boundary :=
  Offset.boundary Reserves.laws

theorem SourceRestriction : GuardLimit.ValidService ∧ GuardLimit.Spurious :=
  GuardLimit.limit Reserves.laws

theorem Replay.direct : Replay.Graph := Replay.witnesses Reserves.laws

theorem WindowProof.direct : WindowProof.Claim :=
  WindowProof.attach Reserves.laws
    (WindowProof.viaOutputs WindowProof.window WindowProof.prior) Final

end
#print axioms Fixed50.Universality
#print axioms Fixed50.AllTables
#print axioms Fixed50.LiteralBoundary
#print axioms Fixed50.SourceRestriction
#print axioms Fixed50.Replay.direct
#print axioms Fixed50.WindowProof.direct
end Fixed50

namespace Fixed50.Eight
open Bare Relay Free Physical
open Fixed50.Cube (Layout Mask Incl Cost gap)
open Fixed50.Faces (interval)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192


theorem showcase :
    SizeH.nodes x=1403805 ∧ height x=8427 ∧
    ∃ (a : Tree) (f : Mask → Tree),
      Path x a ∧ Layout ids a f ∧ LastClock.SetUp frontier a f ∧
      Subtree.Seen frontier f ∧
      Count f (rank 0) 256 ∧ Count f (rank 1) 1024 ∧ Count f (rank 2) 1792 ∧
      Count f (fun _ => true) 6561 ∧
      ∀ b c, (Path (f b) (f c) ↔ Incl ids b c) ∧
        (Incl ids b c → Cost (gap ids b c) (f b) (f c) ∧
          ∀ k, Cost k (f b) (f c) → gap ids b c ≤ k) := by
  obtain ⟨a,f,p,_,l,s⟩ := LastClock.drawHere 0 table [] plan
  obtain ⟨b,e,t,u⟩ := count l
  exact ⟨measures.2.2.1,measures.2.2.2,a,f,p,l,s,s.seen,b,e,t,u,fun _ _ => ⟨l.order,Cube.cube_distance l⟩⟩


#print axioms Fixed50.Eight.showcase
end Fixed50.Eight
