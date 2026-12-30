import RelayCommitment

/- Soundness and persistence for ANY free reduct and ANY further path.
   No cofinality, prescribed simulation schedule or prepared form. -/
namespace Relay.SignalPath
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live Span)
open Search (Bits)
open Look (scan arms spot)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}

open Look (walk Label)
variable {s : Bits} {label : Label n}

theorem safeAt (law : Laws v) (g : Node v p M u c ids x) (h : Path x y)
    (k : Path y z) (e : walk p s c y=some label) :
    Forest.source M s c=some label ∧ walk p s c z=some label := by
  induction s generalizing c ids x y z with
  | nil => exact ⟨e,e⟩
  | cons i s ih =>
    obtain ⟨_,a|⟨br,d,t,f⟩⟩ := inspect law g h
    · rw [walk,a] at e;contradiction
    obtain ⟨l,r,j,b₀,b₁⟩ := t.2 z k
    rw [walk,t.1] at e
    rw [walk,j,Forest.source.eq_def]
    dsimp only
    have b : Path (d i) (bif i then r else l) := by cases i;exact b₀;exact b₁
    have q : (bif i then d true else d false)=d i := by cases i <;> rfl
    simp only [q] at e
    obtain ⟨a,p₀⟩ := f i
    cases a₁ : spot p c (d i) with
    | none => rw [a₁] at e;contradiction
    | some ans =>
      rw [a₁] at e
      unfold Arm at a
      cases w : M i c.q c.a with
      | none =>
        rw [w] at a
        obtain ⟨_,q,o⟩ := a
        obtain ⟨rfl,u⟩ := terminal q o p₀ a₁
        rw [u _ b]
        exact ⟨by cases s <;> exact e,e⟩
      | some act =>
        obtain ⟨j,w₁,w₂⟩ := act
        rw [w] at a
        obtain ⟨_,q,o⟩ := a
        obtain ⟨rfl,caseAt,u⟩ := running law q o p₀ a₁
        rw [u _ b]
        change walk p s (Tape.move c j w₁ w₂) (d i)=some label at e
        rcases caseAt with r|blank
        · exact ih o r b e
        · cases s with
          | nil => exact ⟨e,e⟩
          | cons i s => rw [walk,blank] at e;contradiction

theorem suffix {r : List Tree} (v : Version) (w u : Bits)
    (h : Markers.safe (Contract.chain x (Service.extra v w u)))
    (f : Rel (Service.extra v w u) r) (y : Tree) (s : Bits) :
    walk p s c (Contract.chain y r)=walk p s c y := by
  cases s with
  | nil => rfl
  | cons i s => rw [walk,Fibre.skipBoot _ _ _ h f,walk]

theorem whole (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits)
    (h : Path (Compile.machine v (Cycle.image p M u) w) y)
    (k : Path y z) (e : walk p s (Contract.input p w) y=some label) :
    Forest.source M s (Contract.input p w)=some label ∧
      walk p s (Contract.input p w) z=some label := by
  obtain ⟨b,x,f,t,g⟩ := init law (Cycle.image p M u) w
  have node : Node v p M u (Contract.input p w) [] x := ⟨_,Cycle.init p M u w,g⟩
  have live := (nodeLive law node).up t.path
  have safe := Markers.Guard.physical v _ _ f.1
  rcases f.2 y h with a|d
  · obtain ⟨m,r,rfl,h₁,h₂⟩ := Fibre.separate live a
    obtain ⟨m',r',rfl,j₁,j₂⟩ := Fibre.separate (live.down h₁) k
    rw [suffix _ _ _ safe h₂] at e
    rw [suffix _ _ _ safe (Cone.compose h₂ j₂)]
    rcases t.current h₁ with q|⟨_,_,_,q⟩
    · exact safeAt law node q j₁ e
    · cases s with
      | nil => exact ⟨e,e⟩
      | cons i s => rw [walk,q.2.1] at e;contradiction
  · cases s with
    | nil => exact ⟨e,e⟩
    | cons i s => rw [walk,d] at e;contradiction

#print axioms Relay.SignalPath.safeAt
#print axioms Relay.SignalPath.suffix
#print axioms Relay.SignalPath.whole
end Relay.SignalPath
