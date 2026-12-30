import RelayShortCells

/- The depth depends on the state count and the fixed dictionaries.
   It is independent of the program, the tape, the cap and the reduction. -/
namespace Relay.ShortHeader
open Bare Bare.Tree Input
open ShapeCode (clip)
open Radius (height)
open Blocks (digit Version)
open Search (Bits)
open Extract (pre gap)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {d n : Nat} {t a : Tree} {r : Bits} {v : Version}

def high : List Tree → Nat
 | [] => 0
 | a::l => max (height a) (high l)

theorem covered {l : List Tree} (h : a∈l) : height a≤high l := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rw [high]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def alphabet (v : Version) := A::(gap ++ (digit v false ++ digit v true))
def ceiling := max (high (alphabet .relay)) (high (alphabet .balanced))
def band (v : Version) (r : Bits) :=
  List.replicate (27+5*r.length) A ++ (gap ++ r.flatMap (digit v))

theorem small (v : Version) (r : Bits) : ∀ a∈band v r,height a≤ceiling := by
  intro a e
  have g : a∈alphabet v := by
    rcases List.mem_append.mp e with f|f
    · have h : a=A := (List.mem_replicate.mp f).2
      exact List.mem_cons.mpr (.inl h)
    · apply List.mem_cons_of_mem
      rcases List.mem_append.mp f with f|f
      · exact List.mem_append.mpr (.inl f)
      · obtain ⟨b,_,h⟩ := List.mem_flatMap.mp f
        exact List.mem_append.mpr (.inr (List.mem_append.mpr (by cases b;exact .inl h;exact .inr h)))
  apply Nat.le_trans (covered g)
  cases v
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

def longest (n : Nat) := 4*n*(5+2*Trailer.width n)+Trailer.width n
def bound (n : Nat) := 3*(141+79+17*longest n)+ceiling+1

theorem size (v : Version) (g : Trailer.Allowed n r.length) :
    (band v r).length≤79+17*longest n := by
  have l (s : Bits) : (s.flatMap (digit v)).length≤12*s.length := by
    induction s with
    | nil => simp
    | cons b s ih =>
      have k : Parse.stride v≤12 := by cases v <;> decide
      rw [List.flatMap_cons,List.length_append,Parse.width,List.length_cons]
      omega
  have m : r.length≤longest n := g.2.1
  rw [band,List.length_append,List.length_replicate,List.length_append,Extract.gapSize]
  have := l r
  omega

theorem segment (w : Bits) (h : t≠S) (g : Trailer.Allowed n r.length)
    (b : bound n ≤ d) (v : Version) :
    ∃ xs, (cells (clip d (load (Compile.data v r w) t))).drop 141=band v r++xs := by
  let z := Extract.romGap ++ (w.flatMap (digit v) ++ (Parse.finish ++ [A]))
  have q : Compile.data v r w=pre r.length ++ (band v r ++ z) := by
    rw [Extract.expand]
    simp only [band,z,List.append_assoc]
  have p := Extract.preSize r.length
  have m := size v g
  unfold bound at b
  rw [q,← p,skip _ _ h (by omega)]
  exact exactCells _ _ h (small v r) (by omega)

#print axioms Relay.ShortHeader.covered
#print axioms Relay.ShortHeader.small
#print axioms Relay.ShortHeader.size
#print axioms Relay.ShortHeader.segment
end Relay.ShortHeader
