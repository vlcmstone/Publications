import RelayForest

/- Exact pointwise equality on every address, including silence on hidden
   siblings and all descendants below a missing action. -/
namespace Relay.Forest
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Look (Hinge spot walk arms scan)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {i : Bool} {l r : Shape}

theorem width {q : Shape} (g : Side v p M u q c i x) : 3≤ar x := by
  induction q generalizing i c x with
  | leaf => exact g.1
  | fork l r hl _ =>
    rw [Side] at g
    unfold Edge at g
    split at g
    · exact (Look.halt g).1
    · obtain ⟨a,b,t,rfl,_,_,f,_⟩ := g
      have h := hl f
      unfold duo
      rw [LeftmostH.width,ar]
      omega

theorem shown (g : Stage v p M u l r c ids x) (h : 8∉ids) :
    ∃ a b, arms (scan x).2=some (a,b) ∧ Side v p M u l c false a ∧ Side v p M u r c true b := by
  obtain ⟨a,b,t,rfl,k,_,f,d⟩ := g
  exact ⟨a,b,by simp [Look.fork k h,arms,width f],f,d⟩

theorem onStep {z : Fin n} {w d : Bool}
    (g : Stage v p M u l r (Tape.move c z w d) (Canopy.packet p z w d) x) :
    spot p c x=some (.inr (Tape.move c z w d)) := by
  obtain ⟨a,b,t,rfl,k,_,_,_⟩ := g
  have b : Canopy.packet p z w d ≠ [] := by intro e;cases e
  simp [spot,Look.fork k (Look.packet _ _ _ _),b,Look.recover]

def view (M : ROM.Machine n) : Bits → Shape → Shape → Tape.Cfg n → Option (Look.Label n)
  | [],_,_,c => some (c,none)
  | i::s,l,r,c =>
    match (bif i then r else l) with
    | .leaf => none
    | .fork a b =>
      match M i c.q c.a with
      | none => Look.terminal c (Cycle.result c) s
      | some (z,w,d) => view M s a b (Tape.move c z w d)

theorem correct (g : Stage v p M u l r c ids x) (h : 8∉ids) (s : Bits) :
    walk p s c x=view M s l r c := by
  induction s generalizing l r c ids x with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨a,b,e,f,d⟩ := shown g h
    have j : Side v p M u (bif i then r else l) c i (bif i then b else a) := by
      cases i
      · exact f
      · exact d
    rw [Look.walk,e,view]
    generalize (bif i then r else l) = q at j ⊢
    cases q with
    | leaf =>
      have k := silent j
      simp only [k]
    | fork l r =>
      rw [Side] at j
      unfold Edge at j
      cases z : M i c.q c.a with
      | none =>
        rw [z] at j
        have k := Look.stopped (p:=p) (c:=c) j
        simp only [k]
      | some a =>
        obtain ⟨q,w,d⟩ := a
        rw [z] at j
        have k := onStep (c:=c) (z:=q) (w:=w) (d:=d) j
        simp only [k]
        exact ih (l:=l) (r:=r) (c:=Tape.move c q w d) j (Look.packet _ _ _ _)

#print axioms Relay.Forest.width
#print axioms Relay.Forest.shown
#print axioms Relay.Forest.onStep
#print axioms Relay.Forest.correct
end Relay.Forest
