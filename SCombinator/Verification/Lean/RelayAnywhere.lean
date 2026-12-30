import RelayFreshBoot
import RelayFreshUnit
import RelayConcord

/- Start at an arbitrary free descendant, including after speculative
   developments. First materialize the current W, then extend it once.
   V can catch up during materialization. -/
namespace Relay.Focus
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
open Report (action)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}

theorem anywhere (h : Path (seed v p M w) x) (q : W n x s=some (c,none))
    (k : W n x (s++[i])=none) :
    ∃ y z, Path x y ∧ Path y z ∧ observe n y=W n x ∧ W n y=W n x ∧
      observe n z=W n z ∧ W n z (s++[i])=some (action M i c) ∧
      SameOff n (s++[i]) x z ∧ Joint n (s++[i]) y z := by
  have law := Canopy.certified v
  obtain ⟨y,f,_⟩ := realize h
  have hy := h.trans f.path
  have eq := equal h f
  have eq' := (equal hy f.settled).trans eq.symm
  have g : Fresh.Fixed v p M (Blocks.trailer p) y :=
    ⟨(Early.global law p M (Blocks.trailer p) w).down hy,f.settled⟩
  have d := (Fresh.root law p M (Blocks.trailer p) w).down hy
  have e := Report.child (sound h q).1 i
  rw [eq,Fibre.knows v p M w hy] at q k
  obtain ⟨z,a,m,l,j,u⟩ := Fresh.extend law g d q k
  have hz := hy.trans m
  have ez := equal hz l.2
  have now : W n z (s++[i])=some a := by rw [ez,Fibre.knows v p M w hz];exact j
  have diff : Report.SameOff n (s++[i]) y z := by
    intro t b
    rw [Fibre.knows v p M w hy,Fibre.knows v p M w hz]
    exact u _ b
  have same : SameOff n (s++[i]) x z := by
    intro t b
    rw [eq,ez]
    exact diff _ b
  refine ⟨y,z,f.path,m,eq.symm,eq',ez.symm,now.trans ?_,same,diff,?_⟩
  · exact (sound hz now).1.symm.trans e
  · intro t b;rw [eq'];exact same _ b

theorem singleChange (h : Path (seed v p M w) x) (f : SameOff n s x z)
    (g : Path x y) (k : Path y z) (off : W n x s=none) :
    W n y=W n x ∨ W n y=W n z := by
  obtain ⟨a,b⟩ := between h f g k
  cases t : W n y s with
  | none =>
    left;funext r
    by_cases eq : r=s
    · subst r;rw [off,t]
    · exact (a _ eq).symm
  | some e =>
    right;funext r
    by_cases eq : r=s
    · subst r;rw [(sound (h.trans g) t).2 z k,t]
    · exact b _ eq

theorem frontier (h : Path (seed v p M w) x) (q : W n x s=some (c,none))
    (k : W n x (s++[i])=none) :
    ∃ z, Path x z ∧ W n z (s++[i])=some (action M i c) ∧
      SameOff n (s++[i]) x z ∧ observe n z=W n z ∧
      ∀ y, Path x y → Path y z → W n y=W n x ∨ W n y=W n z := by
  obtain ⟨_,_,a,b,_,_,e,f,g,_⟩ := anywhere h q k
  exact ⟨_,a.trans b,f,g,e,fun _ m j => singleChange h g m j k⟩

#print axioms Relay.Focus.anywhere
#print axioms Relay.Focus.singleChange
#print axioms Relay.Focus.frontier
end Relay.Focus
