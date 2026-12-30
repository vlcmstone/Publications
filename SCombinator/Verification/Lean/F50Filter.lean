import F50Rows
import RelayStandard

/- One symbol per transition, no signal at end of input. The output
   adapter is defined on all tapes, even incomplete or malformed ones. -/
namespace Fixed50.CellReader
open Bare Bare.Tree Relay
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {α : Type}

abbrev Machine (α : Type) := α → Bool → α × Word

def send (m : Machine α) : α → Word → Word
  | _, [] => []
  | q, b::w => (m q b).2 ++ send m (m q b).1 w

def post (m : Machine α) : α → Word → α
  | q, [] => q
  | q, b::w => post m (m q b).1 w

theorem concat (m : Machine α) (q : α) (w r : Word) :
    send m q (w++r) = send m q w ++ send m (post m q w) r := by
  induction w generalizing q with
  | nil => rfl
  | cons b w h =>
    simp only [List.cons_append,send,h,post,List.append_assoc]

theorem after (m : Machine α) (q : α) (w r : Word) :
    post m q (w++r) = post m (post m q w) r := by
  induction w generalizing q with
  | nil => rfl
  | cons b w h => exact h _

inductive Mode where
  | seek (i : Fin 30)
  | hold (i : Fin 9) (b : Bool)

open Mode

def fire : Machine Mode
  | .seek ⟨0,_⟩, b => (.hold 8 b,[])
  | .seek ⟨i+1,h⟩, _ => (.seek ⟨i,by omega⟩,[])
  | .hold ⟨0,_⟩ b, _ => (.seek 3,[b])
  | .hold ⟨i+1,h⟩ b, _ => (.hold ⟨i,by omega⟩ b,[])

def first : Mode := seek 29
def decode := send fire first

theorem tiny (q : Mode) (b : Bool) : (fire q b).2.length ≤ 1 := by
  match q with
  | .seek ⟨0,_⟩ | .seek ⟨_+1,_⟩ | .hold ⟨0,_⟩ _ | .hold ⟨_+1,_⟩ _ => simp [fire]

theorem wait (k i : Nat) (w : Word) (p : i+k<30) :
    send fire (seek ⟨i+k,p⟩) w = send fire (seek ⟨i,by omega⟩) (w.drop k) := by
  induction k generalizing w with
  | zero => rfl
  | succ k h =>
    cases w with
    | nil => simp [send]
    | cons b w => exact h w (by omega)

theorem held (w : Word) (i : Fin 9) (b : Bool) :
    send fire (hold i b) w =
      if i.val+1 ≤ w.length then b :: send fire (seek 3) (w.drop (i.val+1)) else [] := by
  induction w generalizing i with
  | nil => simp [send]
  | cons a w h =>
    obtain ⟨i,u⟩ := i
    cases i with
    | zero => simp [send,fire]
    | succ i =>
      change send fire (hold ⟨i,by omega⟩ b) w =
        if i+1+1 ≤ w.length+1 then b :: send fire (seek 3) (w.drop (i+1)) else []
      simp only [show i+1+1 ≤ w.length+1 ↔ i+1 ≤ w.length by omega]
      exact h _

theorem found (w : Word) (i : Fin 30) :
    send fire (seek i) w =
      if i.val+10 ≤ w.length then
        w.getD i.val false :: send fire (seek 3) (w.drop (i.val+10)) else [] := by
  induction w generalizing i with
  | nil => simp [send]
  | cons a w h =>
    obtain ⟨i,u⟩ := i
    cases i with
    | zero =>
      change send fire (hold 8 a) w =
        if 9+1 ≤ w.length+1 then a :: send fire (seek 3) (w.drop 9) else []
      simp only [show 9+1 ≤ w.length+1 ↔ 9 ≤ w.length by omega]
      exact held w 8 a
    | succ i =>
      change send fire (seek ⟨i,by omega⟩) w =
        if i+10+1 ≤ w.length+1 then (a::w).getD (i+1) false ::
          send fire (seek 3) (w.drop (i+10)) else []
      simp only [show i+10+1 ≤ w.length+1 ↔ i+10 ≤ w.length by omega,
        List.getD_cons_succ]
      exact h _

theorem cells (n : Nat) (w r : Word) (e : w.length/13=n) :
    (Standard.loop (w,r) n).2 = r ++ send fire (seek 3) w := by
  induction n generalizing w r with
  | zero =>
    have u : ¬ (3 : Fin 30).val+10 ≤ w.length := by change ¬13 ≤ w.length; omega
    rw [found,ite_eq_right u,List.append_nil]; rfl
  | succ n h =>
    have u : (3 : Fin 30).val+10 ≤ w.length := by change 13 ≤ w.length; omega
    have d : (w.drop 13).length/13=n := by rw [List.length_drop]; omega
    rw [found w,ite_eq_left u,Standard.loopSucc,Standard.step,h _ _ d,List.append_assoc]; rfl

theorem exactTape (w : Word) : decode w = Standard.out w := by
  change send fire (seek ⟨3+26,by decide⟩) w =
    (Standard.loop (w.drop 26,[]) ((w.drop 26).length/13)).2
  rw [wait 26 3 w (by decide),cells _ _ _ rfl]; rfl

theorem length (w : Word) (q : Mode) : (send fire q w).length ≤ w.length := by
  induction w generalizing q with
  | nil => exact Nat.le_refl _
  | cons b w h =>
    rw [send,List.length_append,List.length_cons]
    have x := tiny q b
    have y := h (fire q b).1
    omega

end

#print axioms Fixed50.CellReader.concat
#print axioms Fixed50.CellReader.after
#print axioms Fixed50.CellReader.tiny
#print axioms Fixed50.CellReader.wait
#print axioms Fixed50.CellReader.held
#print axioms Fixed50.CellReader.found
#print axioms Fixed50.CellReader.cells
#print axioms Fixed50.CellReader.exactTape
#print axioms Fixed50.CellReader.length
end Fixed50.CellReader
