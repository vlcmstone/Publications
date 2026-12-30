import RelayColumnRange
import RelayDirectRead

/- A finite list for all query vectors. None of the algorithms computes
   this list when deciding a query. -/
namespace Relay.DirectRead
open Bare Bare.Tree
open Question (Cube)
open Column (product both)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α : Type} {n m : Nat}

def link {k : Nat} (a : α) (f : Fin k → α) : Fin (k+1) → α
 | ⟨0,_⟩ => a
 | ⟨j+1,h⟩ => f ⟨j,Nat.lt_of_succ_lt_succ h⟩

def functions (s : List α) : (k : Nat) → List (Fin k → α)
 | 0 => [Fin.elim0]
 | k+1 => product link s (functions s k)

theorem functionSupport {s : List α} (e : ∀ a,a∈s) (k : Nat) :
    ∀ f,f∈functions s k := by
  induction k with
  | zero =>
    intro f
    have q : f=Fin.elim0 := funext (fun x => Fin.elim0 x)
    rw [q];exact List.Mem.head _
  | succ k ih =>
    intro f
    let tail (i : Fin k) := f i.succ
    have q : link (f 0) tail=f := by
      funext i
      obtain ⟨j,h⟩ := i
      cases j <;> rfl
    have h := both link (e (f 0)) (ih tail)
    rw [q] at h
    exact h

def bits := [true,false]
def vectors (n m : Nat) := functions (functions (functions bits m) n) n

theorem bit (b : Bool) : b∈bits := by cases b <;> simp [bits]
theorem vector (f : Cube n m) : f∈vectors n m :=
  functionSupport (functionSupport (functionSupport bit m) n) n f

def optional (l : List α) := none::(l.map some)
theorem opt {s : List α} (e : ∀ a,a∈s) (q : Option α) : q∈optional s := by
  cases q with
  | none => exact List.Mem.head _
  | some a => exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨_,e a,rfl⟩)

theorem letters (x : Tree) : ∀ i∈(Look.scan x).1,i∈Compile.marks := by
  induction x with
  | S => intro i e;contradiction
  | app a b ih _ =>
    rw [Look.scan]
    cases h : Markers.note b with
    | none => exact ih
    | some j =>
      by_cases d : j=8
      · simp [d]
      · simp only [ite_eq_right d]
        intro i e
        rcases List.mem_cons.mp e with rfl|u
        · exact List.mem_of_find?_eq_some h
        · exact ih i u

#print axioms Relay.DirectRead.functionSupport
#print axioms Relay.DirectRead.vector
#print axioms Relay.DirectRead.opt
#print axioms Relay.DirectRead.letters
end Relay.DirectRead
