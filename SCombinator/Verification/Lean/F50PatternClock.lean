import F50PatternBridge
import F50Certification

/- Add a different implementation of the first stage to the same file.
   All three decoders see the same bits. The extra event uses only
   measured prefix lengths inside its specification, never in the code. -/
namespace Fixed50.WindowProof
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter frame applyCode encodeAt)
open Fixed50.Result (tree)
open Fixed50.Transcript (OneFile Denotes)
open Fixed50.PulseRoot (read)
open Fixed50.Recorded (Visible)
open Fixed50.ExactDecoders (early)
open Fixed50.Compact (Chosen Device Reports AtDate)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Reader (k : Device) := Chosen k ∨ k = read

def Three (p : Word) :=
  (∀ k : Device, Reader k → ∀ c f, Denotes c f ↔
    ∀ x y, y ∈ f x ↔ Reports k (tree p (frame c x)) y) ∧
  (∀ k : Device, Reader k → ∀ f : Word →. Word, Partrec f ↔
    ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports k (tree p (frame c x)) y) ∧
  ∀ c x y, y ∈ applyCode c x ↔ ∃! j,
    Visible (tree p (frame c x)) p (frame c x) y j ∧
    AtDate read (tree p (frame c x)) y j

theorem third (h : Agreement) {n : Nat} (q : Fin n) (M : ROM.Machine n)
    (all : OneFile (file q M)) : Three (file q M) := by
  let p := file q M
  have v := present h q M all
  refine ⟨?_,?_,?_⟩
  · intro k r
    rcases r with ok|rfl
    · exact fun c f => all.2.2.1 c f k ok
    · exact v.1
  · intro k r
    rcases r with ok|rfl
    · exact all.2.2.2.2.1 k ok
    · exact v.2
  · intro c x y
    have d := (all.1 c x).2.2.2.1 y
    have extra (j : Nat) (w : Visible (tree p (frame c x)) p (frame c x) y j) :
        AtDate read (tree p (frame c x)) y j := by
      obtain ⟨_,_,_,_,a,_⟩ := w
      refine ⟨a.1,?_⟩
      intro b t g
      have e := (h q M (Standard.input (frame c x))).2 b t g
      have r := a.2 b t g
      rw [early,FastPhase.reference] at r
      rw [e]
      exact r
    rw [d]
    constructor
    · rintro ⟨j,w,u⟩
      exact ⟨j,⟨w,extra j w⟩,fun i z => u i z.1⟩
    · rintro ⟨j,w,u⟩
      exact ⟨j,w.1,fun i z => u i ⟨z,extra i z⟩⟩

def Claim :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    let p := file q (Blocks.twin T)
    WordRoot.Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
    OneFile p ∧ Three p ∧
    (∀ c f, Denotes c f ↔ ∀ x, Recorded.Run q T c f x) ∧
    (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, Recorded.Run q T c f x)

theorem attach (laws : Simulation.Laws) (agree : Compared) (core : Certification.Claim) : Claim := by
  obtain ⟨_,n,T,q,_,_,s,g,_,_,w,_,run,all⟩ := core
  exact ⟨n,T,q,s,g,w,third (physical laws agree) q (Blocks.twin T) w,run,all⟩

end
#print axioms Fixed50.WindowProof.attach
#print axioms Fixed50.WindowProof.third
end Fixed50.WindowProof
