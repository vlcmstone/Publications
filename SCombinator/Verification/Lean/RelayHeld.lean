import RelayQuietEnd
import RelayAddress

/- The positive observations made on a prepared term survive every
   finite free path. Hidden siblings are allowed to become visible. -/
namespace Relay.Fibre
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

open Forest (Stage Side view)
open Look (scan arms spot)
variable {law : Service.Laws v} {word : Bits} {label : Look.Label n}

theorem stage (law : Service.Laws v) (g : Stage v p M u l q c ids x) : Live x := by
  obtain ⟨a,b,t,rfl,_,_,f,_⟩ := g
  exact (side law f).extra (b::t)

theorem reveal (law : Service.Laws v) (g : Stage v p M u l q c ids x)
    (h : 8∉ids) (f : Path x y) :
    ∃ a b d e, scan y=(ids,some (app d e)) ∧ arms (scan y).2=some (d,e) ∧
      Side v p M u l c false a ∧ Side v p M u q c true b ∧ Path a d ∧ Path b e := by
  obtain ⟨a,b,t,rfl,k,o,j,w⟩ := g
  obtain ⟨d,e,s,rfl,f₁,f₂,v⟩ := pair (side law j) f
  have s₁ := held h k o v d e
  exact ⟨_,_,_,_,s₁,by simp [s₁,arms,((side law j).down f₁).wide],j,w,f₁,f₂⟩

theorem paid (law : Service.Laws v) {j : Fin n} {w d : Bool}
    (g : Stage v p M u l q (Tape.move c j w d) (Canopy.packet p j w d) x)
    (f : Path x y) : spot p c y=some (.inr (Tape.move c j w d)) := by
  obtain ⟨_,_,_,_,h,_⟩ := reveal law g (Look.packet _ _ _ _) f
  have k : Canopy.packet p j w d ≠ [] := by intro e;cases e
  simp [spot,h,k,Look.recover]

theorem stopped (g : Done v w x) (f : Path x y) : spot p c y=some (.inl w) := by
  obtain ⟨b,h,e⟩ := finish g f
  unfold Beacon.On at h
  simp [spot,b,h,e]

theorem retain (law : Service.Laws v) (g : Stage v p M u l q c ids x) (h : 8∉ids)
    (f : Path x y) (e : view M word l q c=some label) :
    Look.walk p word c y=some label := by
  induction word generalizing l q c ids x y with
  | nil => exact e
  | cons i s ih =>
    obtain ⟨a,b,d,t,_,v₀,k,j,p₀,p₁⟩ := reveal law g h f
    have m : Side v p M u (bif i then q else l) c i (bif i then b else a) := by
      cases i;exact k;exact j
    have r : Path (bif i then b else a) (bif i then t else d) := by
      cases i;exact p₀;exact p₁
    rw [Look.walk,v₀]
    rw [view] at e
    generalize (bif i then q else l) = z at m e
    cases z with
    | leaf => contradiction
    | fork l q =>
      rw [Side] at m
      unfold Canopy.Edge at m
      cases z : M i c.q c.a with
      | none =>
        rw [z] at m e
        simp only [stopped (p:=p) (c:=c) m r]
        exact e
      | some a =>
        obtain ⟨a,w,d⟩ := a
        rw [z] at m e
        have k := paid law (c:=c) (j:=a) (w:=w) (d:=d) m r
        simp only [k]
        exact ih (l:=l) (q:=q) (c:=Tape.move c a w d) m (Look.packet _ _ _ _) r e

#print axioms Relay.Fibre.stage
#print axioms Relay.Fibre.reveal
#print axioms Relay.Fibre.paid
#print axioms Relay.Fibre.stopped
#print axioms Relay.Fibre.retain
end Relay.Fibre
