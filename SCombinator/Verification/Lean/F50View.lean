import F50Field
import F50Numbering
import RelayPreview

/- Only the normalized state 0 and the retrieved tape are needed.
   No call to spot at the root. The root's [50] is never a child packet. -/
namespace Fixed50.View
open Bare Relay Free Physical
open Relay.Look (Label)
open Relay.Early (Patch localRead)
open Recall (readRaw recover)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}
  {x y t : Tree} {d : Option (Label n)} {s : Word}

def V (n : Nat) (x : Tree) (s : Word) : Option (Label n) :=
  if g : 0 < n then
    (readRaw x).bind fun b => Look.walk ⟨0,g⟩ s (Contract.input ⟨0,g⟩ b.2) x
  else none

def poll (n k : Nat) (x : Tree) (s : Word) : Option (Option (Label n)) :=
  if g : 0 < n then
    match readRaw x with
    | none => some none
    | some (_,w) => localRead ⟨0,g⟩ k x (Contract.input ⟨0,g⟩ w) s
  else some none

noncomputable def W (n : Nat) (x : Tree) (s : Word) : Option (Label n) := by
  classical
  exact if h : ∃ d, ∃ k, poll n k x s=some d then h.choose else none

def target (q : Fin n) (M : ROM.Machine n) (z s : Word) :=
  (Forest.source M s (Contract.input q z)).map (Numbering.label q)

theorem normalized (q : Fin n) (M : ROM.Machine n) (z : Word) :
    atInput q M z = atInput (ROM.zero q) (Numbering.normalized q M) z := by
  rw [atInput,atInput,Numbering.serialized]
theorem dimension (h : Path (atInput q M z) x) :
    (readRaw x).map (fun p => Numbering.records p.1 / 4) = some n := by
  rw [recover h,Option.map_some]
  dsimp only
  rw [Numbering.size]
  congr 1
  omega
theorem knows (h : Path (atInput q M z) x) (s : Word) :
    V n x s = Look.walk (ROM.zero q) s (Contract.input (ROM.zero q) z) x := by
  rw [V,dite_eq_left (show 0<n from (ROM.zero q).isLt),recover h]
  rfl
theorem root (h : Path (atInput q M z) x) :
    V n x [] = some (Contract.input (ROM.zero q) z,none) := by
  rw [knows h]; rfl
theorem header (h : Path (atInput q M z) x) (k : Nat) (s : Word) :
    poll n k x s=localRead (ROM.zero q) k x (Contract.input (ROM.zero q) z) s := by
  rw [poll,dite_eq_left (show 0<n from (ROM.zero q).isLt),recover h]
  rfl
theorem computed (h : Path (atInput q M z) x) (f : Patch x y) (s : Word) :
    (∃ k, poll n k x s=some d) ↔ V n y s=d := by
  simp only [header h,knows (h.trans f.path)]
  exact f.exact
theorem equal (h : Path (atInput q M z) x) (f : Patch x y) : W n x=V n y := by
  funext s
  have t : ∃ d, ∃ k, poll n k x s=some d := ⟨_,(computed h f s).mpr rfl⟩
  rw [W,dite_eq_left t]
  exact ((computed h f s).mp t.choose_spec).symm
theorem total (h : Path (atInput q M z) x) (f : Patch x y) :
    (∃ k, ∀ m ≥ k, ∀ s, poll n m x s=some (W n x s)) ∧
    ∀ s d, (∃ k, poll n k x s=some d) ↔ W n x s=d := by
  obtain ⟨k,g⟩ := f.adequate (ROM.zero q)
  rw [equal h f]
  refine ⟨⟨k,?_⟩,fun s _ => computed h f s⟩
  intro m r s
  rw [header h,knows (h.trans f.path)]
  exact g m r _ _
theorem material (h : Path (atInput q M z) x) (f : Patch x y) :
    Path x y ∧ W n x=V n y ∧ W n y=W n x :=
  ⟨f.path,equal h f,(equal (h.trans f.path) f.settled).trans (equal h f).symm⟩

def Includes (a b : Word → Option (Label n)) :=
  ∀ s e, a s=some e → b s=some e

theorem monotone (h : Path (atInput q M z) x) (g : Path x t)
    {u} (f : Patch x y) (k : Patch t u)
    (v : ∀ a b, Path (atInput q M z) a → Path a b → Includes (V n a) (V n b)) :
    Includes (W n x) (W n t) := by
  rw [equal h f,equal (h.trans g) k]
  exact v _ _ (h.trans f.path) (f.monotone k g)

theorem least (h : Path (atInput q M z) x) (f : Patch x y)
    (U : Tree → Word → Option (Label n))
    (major : ∀ u, Path (atInput q M z) u → Includes (V n u) (U u))
    (invariant : U y = U x) : Includes (W n x) (U x) := by
  rw [equal h f,← invariant]
  exact major _ (h.trans f.path)

#print axioms Fixed50.View.normalized
#print axioms Fixed50.View.dimension
#print axioms Fixed50.View.knows
#print axioms Fixed50.View.root
#print axioms Fixed50.View.header
#print axioms Fixed50.View.computed
#print axioms Fixed50.View.equal
#print axioms Fixed50.View.total
#print axioms Fixed50.View.material
#print axioms Fixed50.View.monotone
#print axioms Fixed50.View.least
end Fixed50.View
