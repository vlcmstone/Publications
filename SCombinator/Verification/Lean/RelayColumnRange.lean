import RelayColumnLayer

/- Explicit finite supports. These lists specify a size-independent
   carrier, not an instruction to allocate the entire transition table. -/
namespace Relay.Column
open Bare Bare.Tree
open ShapeCode (clip)
open Markers (note)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α β γ : Type} {a : α} {b : β} {l : List α} {r : List β} {B k : Nat}

def product (f : α → β → γ) (l : List α) (r : List β) :=
  l.flatMap fun x => r.map (f x)

theorem both (f : α → β → γ) (x : a∈l) (y : b∈r) : f a b ∈ product f l r :=
  List.mem_flatMap.mpr ⟨_,x,List.mem_map.mpr ⟨_,y,rfl⟩⟩

def shapes : Nat → List Tree
 | 0 => [S]
 | j+1 => S::product app (shapes j) (shapes j)

theorem shape (j : Nat) (x : Tree) : clip j x ∈ shapes j := by
  induction j generalizing x with
  | zero => exact List.Mem.head _
  | succ j ih =>
    cases x with
    | S => exact List.Mem.head _
    | app f a => exact List.mem_cons_of_mem S (both app (ih f) (ih a))

def words (u : List α) : Nat → List (List α)
 | 0 => [[]]
 | j+1 => []::product List.cons u (words u j)

theorem word {u : List α} (d : l.length≤k) (e : ∀ a∈l, a∈u) :
    l∈words u k := by
  induction k generalizing l with
  | zero =>
    have : l=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this];exact List.Mem.head _
  | succ k ih =>
    cases l with
    | nil => exact List.Mem.head _
    | cons h t =>
      rw [List.length_cons] at d
      exact List.mem_cons_of_mem [] (both List.cons (e h (by simp))
        (ih (by omega) (fun a z => e a (List.mem_cons_of_mem _ z))))

theorem prefixWord {u : List α} (k : Nat) (e : ∀ a∈l, a∈u) :
    l.take k∈words u k :=
  word (by rw [List.length_take];omega) (fun _ z => e _ (List.mem_of_mem_take z))

theorem letters (l : List Tree) : ∀ i∈read note l, i∈Compile.marks := by
  intro i h
  obtain ⟨x,_,e⟩ := List.mem_flatMap.mp (List.mem_reverse.mp h)
  cases q : note x with
  | none => rw [q] at e;contradiction
  | some j =>
    rw [q] at e
    obtain rfl : i=j := List.mem_singleton.mp e
    exact List.mem_of_find?_eq_some q

def slices (k B : Nat) (u : List α) :=
  product Slice.mk (words u k) (words Compile.marks B)

theorem hasSlice {u : List α} (f : Tree → α) {v : α → Option Nat}
    (h : ∀ t, v (f t)=note t) (e : ∀ t, f t∈u) (l : List Tree) :
    take v k B (l.map f)∈slices k B u := by
  rw [recode f h]
  apply both
  · apply word
    · simp [take]
    · intro a ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      exact e t
  · exact prefixWord B (letters (l.drop k))

def support (B : Nat) : (j : Nat) → List (Layer j)
 | 0 => shapes ShapeCode.limit
 | j+1 => product Prod.mk (shapes ShapeCode.limit) (slices (j+3) B (support B j))

theorem finiteLayer (B j : Nat) (x : Tree) : project B j x∈support B j := by
  induction j generalizing x with
  | zero => exact shape _ _
  | succ j ih =>
    rw [project,support]
    exact both Prod.mk (shape _ _) (hasSlice _ (eventOK B j) ih _)

theorem finiteWindow (B j : Nat) (x : Tree) :
    window B j x∈slices (j+3) B (support B j) :=
  hasSlice _ (eventOK B j) (finiteLayer B j) _

#print axioms Relay.Column.shape
#print axioms Relay.Column.word
#print axioms Relay.Column.letters
#print axioms Relay.Column.hasSlice
#print axioms Relay.Column.finiteLayer
#print axioms Relay.Column.finiteWindow
end Relay.Column
