import F50Filter

namespace Fixed50.CellReader
open Bare Bare.Tree Relay
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {α : Type}

open Mode

def lag : Mode → Nat
  | seek i => i.val+10
  | hold i _ => i.val+1

theorem noLetter (q : Mode) (w : Word) :
    send fire q w = [] ↔ w.length < lag q := by
  cases q with
  | seek i =>
    rw [found,lag]
    split <;> simp <;> omega
  | hold i b =>
    rw [held,lag]
    split <;> simp <;> omega

theorem earlier {q r : Mode} (h : ∀ w, send fire q w=send fire r w) :
    lag r ≤ lag q := by
  by_contra v
  let w := List.replicate (lag q) false
  have t : w.length=lag q := List.length_replicate
  have u := (noLetter r w).mpr (by omega)
  rw [← h] at u
  have e := (noLetter q w).mp u
  omega

theorem separate {q r : Mode} (h : ∀ w, send fire q w=send fire r w) : q=r := by
  have e := Nat.le_antisymm (earlier (fun w => (h w).symm)) (earlier h)
  cases q with
  | seek i =>
    cases r with
    | seek j =>
      simp only [lag] at e
      exact congrArg seek (Fin.ext (by omega))
    | hold j b => simp only [lag] at e; omega
  | hold i a =>
    cases r with
    | seek j => simp only [lag] at e; omega
    | hold j b =>
      simp only [lag] at e
      have k : i=j := Fin.ext (by omega)
      subst j
      let w := List.replicate (i.val+1) false
      have t : i.val+1 ≤ w.length := by simp [w]
      have g := h w
      simp only [held,ite_eq_left t] at g
      exact congrArg (hold i) (List.cons.inj g).1

theorem seekAfter (k : Nat) (i : Fin 30) (p : i.val+k < 30) :
    post fire (seek ⟨i.val+k,p⟩) (List.replicate k false) = seek i := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [List.replicate_succ]
    exact h (by omega)

theorem holdAfter (k : Nat) (i : Fin 9) (p : i.val+k < 9) (b : Bool) :
    post fire (hold ⟨i.val+k,p⟩ b) (List.replicate k false) = hold i b := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [List.replicate_succ]
    exact h (by omega)

theorem reach (q : Mode) : ∃ w, post fire first w=q := by
  have start (i : Fin 30) : post fire first (List.replicate (29-i.val) false)=seek i := by
    have e : first = seek ⟨i.val+(29-i.val),by omega⟩ :=
      congrArg seek (Fin.ext (by change 29=i.val+(29-i.val); omega))
    rw [e]
    exact seekAfter _ _ _
  cases q with
  | seek i => exact ⟨_,start i⟩
  | hold i b =>
    refine ⟨List.replicate (29-(0 : Fin 30).val) false ++
      b :: List.replicate (8-i.val) false,?_⟩
    rw [after,start]
    change post fire (hold 8 b) _ = _
    have e : (8 : Fin 9)=⟨i.val+(8-i.val),by omega⟩ := Fin.ext (by
      change 8=i.val+(8-i.val)
      omega)
    rw [e]
    exact holdAfter _ _ _ _

def number : Mode → Nat
  | seek i => i.val
  | hold i false => 30+i.val
  | hold i true => 39+i.val

def pick (j : Fin 48) : Mode :=
  if h : j.val<30 then seek ⟨j.val,h⟩
  else if u : j.val<39 then hold ⟨j.val-30,by omega⟩ false
  else hold ⟨j.val-39,by omega⟩ true

theorem index (q : Mode) : number q < 48 := by
  cases q with
  | seek i => rw [number]; omega
  | hold i b => cases b <;> rw [number] <;> omega

theorem unpick (j : Fin 48) : number (pick j)=j.val := by
  unfold pick
  split
  · rfl
  split <;> simp only [number] <;> omega

theorem injective (m : Machine α) (a : α) (h : ∀ w, send m a w=Standard.out w) :
    ∃ f : Mode → α, ∀ q r, f q = f r → q=r := by
  let w (s : Mode) := Classical.choose (reach s)
  have hw (s : Mode) : post fire first (w s)=s := Classical.choose_spec (reach s)
  refine ⟨fun q => post m a (w q),?_⟩
  intro q r e
  have suffix (s : Mode) (v : Word) :
      send m (post m a (w s)) v = send fire s v := by
    have d : ∀ z, send m a z=send fire first z := fun z => (h z).trans (exactTape z).symm
    have j := d (w s ++ v)
    rw [concat,concat,d,hw] at j
    exact List.append_cancel_left j
  apply separate
  intro v
  change post m a (w q)=post m a (w r) at e
  rw [← suffix q v,← suffix r v,e]

theorem lower (m : Machine α) (a : α) (h : ∀ w, send m a w=Standard.out w) :
    ∃ f : Fin 48 → α, ∀ i j, f i = f j → i=j := by
  obtain ⟨f,g⟩ := injective m a h
  refine ⟨fun i => f (pick i),?_⟩
  intro i j e
  exact Fin.ext ((unpick i).symm.trans ((congrArg number (g _ _ e)).trans (unpick j)))

end

#print axioms Fixed50.CellReader.noLetter
#print axioms Fixed50.CellReader.earlier
#print axioms Fixed50.CellReader.separate
#print axioms Fixed50.CellReader.seekAfter
#print axioms Fixed50.CellReader.holdAfter
#print axioms Fixed50.CellReader.reach
#print axioms Fixed50.CellReader.index
#print axioms Fixed50.CellReader.unpick
#print axioms Fixed50.CellReader.injective
#print axioms Fixed50.CellReader.lower
end Fixed50.CellReader
