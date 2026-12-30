import F50Union
import RelayFiniteView

/- Size and depth bounds are different. A chain of new comparable
   addresses requires at least one separate round per address. -/
namespace Fixed50.PhysicalUnion
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.Residue (Ink Col Stable Parallel)
open Fixed50.Backwards (Kept)
open Relay.Fibre (Live)
open Contract (chain)
open LeftmostH (ar)
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t f g : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {ids : List Nat} {d : Level}
open Fixed50.Cube (Mask)
open Fixed50.Residue (Unrestricted one)
open Fixed50.View (W)
variable {v : Mask → Tree} {d₀ : List Nat} {m : Mask} {q : Word} {N : Nat}

theorem assign (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup) {L : List Word} (uniq : L.Nodup)
    (g : ∀ s ∈ L, New n x (v m) s) :
    ∃ B : List Nat, B.Nodup ∧ B.length=L.length ∧ B ⊆ d₀.filter m ∧
        ∀ i ∈ B, ∃ s ∈ L, New n x (v (one i)) s := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons s l ih =>
    obtain ⟨a,u⟩ := List.nodup_cons.mp uniq
    obtain ⟨i,f,r,k⟩ := trigger h j d (g s (by simp))
    obtain ⟨B,b,e,t,w⟩ := ih u (fun s z => g _ (List.mem_cons_of_mem _ z))
    have no : i ∉ B := by
      intro q
      obtain ⟨s',r',j'⟩ := w _ q
      have m := (primitive h j d).2.1 i s s' k j'
      exact a (m.symm ▸ r')
    refine ⟨i::B,List.nodup_cons.mpr ⟨no,b⟩,by simp [e],?_,?_⟩
    · intro a b
      rcases List.mem_cons.mp b with rfl|b
      · exact List.mem_filter.mpr ⟨f,r⟩
      · exact t b
    · intro a b
      rcases List.mem_cons.mp b with rfl|b
      · exact ⟨s,by simp,k⟩
      · obtain ⟨s,z,j⟩ := w a b
        exact ⟨s,List.mem_cons_of_mem _ z,j⟩

theorem capacity (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup) {L : List Word} (uniq : L.Nodup)
    (g : ∀ s ∈ L, New n x (v m) s) : L.length ≤ (d₀.filter m).length := by
  obtain ⟨_,a,b,c,_⟩ := assign h j d uniq g
  rw [← b]
  exact a.length_le_of_subset c

def Round (x y : Tree) :=
  ∃ (v : Mask → Tree) (d : List Nat) (m : Mask), Unrestricted x v d ∧ d.Nodup ∧ v m=y

inductive Rounds : Nat → Tree → Tree → Prop where
  | refl (x : Tree) : Rounds 0 x x
  | cons {x y t : Tree} {i : Nat} : Round x y → Rounds i y t → Rounds (i+1) x t

theorem Round.path (j : Round x y) : Path x y := by
  obtain ⟨_,_,m,q,_,rfl⟩ := j
  exact q.path m

theorem prefixPresent (h : Path (atInput p M z) x)
    {a b : Word} (r : Published n x (a++b)) : Published n x a := by
  obtain ⟨y,_,f,g,_⟩ := Sites.canonical (Screen.localLaw p M z) h
  obtain ⟨e,j⟩ := r
  rw [g,View.knows (h.trans f)] at j
  unfold Published
  simp only [g,View.knows (h.trans f)]
  exact SignalPath.ancestors j

theorem Round.prior (h : Path (atInput p M z) x) (q : Round x y)
    (a : Word) (i : Bool) (t : Published n y (a++[i])) : Published n x a := by
  obtain ⟨_,_,m,j,d,rfl⟩ := q
  by_cases k : Published n x (a++[i])
  · exact prefixPresent h k
  · exact (primitive h j d).2.2 m a [i] ⟨t,k⟩ (by simp)

theorem chain_lower (h : Path (atInput p M z) x) (w : Rounds N x y)
    (a b : Word) (off : ¬Published n x a) (on : Published n y (a++b)) :
    b.length+1 ≤ N := by
  induction w generalizing a b with
  | refl => exact (off (prefixPresent h on)).elim
  | cons j _ ih =>
    cases b with
    | nil => simp
    | cons i b =>
      have q := ih (h.trans j.path) (a++[i]) b (fun t => off (j.prior h a i t))
        (by simpa using on)
      simpa using Nat.add_le_add_right q 1

#print axioms Fixed50.PhysicalUnion.assign
#print axioms Fixed50.PhysicalUnion.capacity
#print axioms Fixed50.PhysicalUnion.Round.path
#print axioms Fixed50.PhysicalUnion.prefixPresent
#print axioms Fixed50.PhysicalUnion.Round.prior
#print axioms Fixed50.PhysicalUnion.chain_lower
end Fixed50.PhysicalUnion
