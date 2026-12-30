import F50Writing
import F50Sight

/- An actual sheet can be laid out by the raw initializer or the
   compressed packer. The logical widths and calls are identical. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input Physical Boundaries
open Machine (Eval)
open Segment (Seg)
open Digits (Skip)
open Packets (a b Packet rawPacket adjusted pack send)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {p : Packet} {t v : List Packet} {u w y : List Tree}
variable {s i j k n : Nat} {d : Bool}

inductive Sheet : List Packet → List Tree → Prop where
  | nil : Sheet [] []
  | cons {p : Packet} {t : List Packet} {u v : List Tree} {j : Nat} :
      Blank p.gap u → j ≤ p.pre-1 → Sheet t v →
      Sheet (p::t) (u++(core p j++v))

theorem Sheet.split (h : Sheet (t++v) w) :
    ∃ a b, w=a++b ∧ Sheet t a ∧ Sheet v b := by
  induction t generalizing w with
  | nil => exact ⟨[],w,rfl,.nil,h⟩
  | cons p t ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ u z j a c f =>
      obtain ⟨x,y,rfl,k,g⟩ := ih f
      exact ⟨_,y,by simp only [List.append_assoc],Sheet.cons a c k,g⟩

theorem packed (h : due i t) : Sheet t (pack d i t).2 := by
  induction t generalizing d i with
  | nil => exact .nil
  | cons p t ih =>
    obtain ⟨k,g⟩ := remit p t
    rw [pack]
    dsimp only
    rw [form,List.append_assoc]
    exact .cons (gapSpec (p:=p) h).1 k (ih g)

theorem raw (h : ∀ p ∈ t, 0<p.pre) : Sheet t (t.flatMap rawPacket) := by
  induction t with
  | nil => exact .nil
  | cons p t ih =>
    have k := h p (by simp)
    have f : rawPacket p = a p.gap ++ core p 0 := by
      have q : a p.pre = [op A (mass A 0)] ++ a (p.pre-1-0) := by
        cases e : p.pre with
        | zero => omega
        | succ n => rw [a,List.replicate_succ,mass]; rfl
      unfold rawPacket
      rw [show a (p.pre+p.post+p.rear) = a p.pre ++ a p.post ++ a p.rear by
        simp only [a,List.replicate_add],q]
      simp only [core,rim,start,List.append_assoc]
    rw [List.flatMap_cons,f,List.append_assoc]
    exact .cons (literals p.gap).1 (Nat.zero_le _) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

def WideEnough (e : Action) := ∀ j, costIn (e.edit j) < width e.dest j

theorem room {z : Line} {e : Action} (g : z ∈ rows) (f : e ∈ z.edges) : WideEnough e := by
  intro j
  unfold costIn
  cases h : pushed (e.edit j) with
  | true =>
    have q : rows.any (fun i => i.edges.any (fun t =>
        decide (t.dest=e.dest) && pushed (t.edit j))) = true :=
      List.any_eq_true.mpr ⟨z,g,List.any_eq_true.mpr ⟨e,f,by simp [h]⟩⟩
    simp only [width,q,ite_true]
    decide
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    unfold width
    split <;> decide

theorem advance (q : Phase) (j : Nat) :
    off q (j+1) = off q j + width q j := by
  simp [off,List.range_succ,List.map_append,List.sum_append]

theorem increasing (q : Phase) (h : j ≤ n) : off q j ≤ off q n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [advance]; omega

def stepPacket (p : Phase) (e : Action) (gap j : Nat) :=
  lane e.dest (e.edit j)
    (rows.length + off e.dest 5 - off e.dest j + off p j) gap j

def Span (p : Phase) (e : Action) (j : Nat) (w : List Tree) :=
  Skip w (off e.dest 5 - off e.dest j) ∧
  ∀ k, j ≤ k → k < 5 → Reach w (off e.dest k - off e.dest j)
    (rows.length + off p k) (changeAt (e.edit k))

theorem prepend (p : Phase) (e : Action) (gap : Nat) (f : WideEnough e) (h : j<5)
    (k : i ≤ (stepPacket p e gap j).pre-1)
    (g : Span p e (j+1) w) : Span p e j (core (stepPacket p e gap j) i ++ w) := by
  let z := stepPacket p e gap j
  let m := off e.dest 5 - off e.dest (j+1)
  have a0 := f j
  have a1 := advance e.dest j
  have a2 := increasing e.dest (show j+1 ≤ 5 by omega)
  have b0 : costIn (e.edit j)+1+z.rear = width e.dest j := by
    change costIn (e.edit j)+1+(width e.dest j-1-costIn (e.edit j)) = _
    omega
  have b1 : z.pre=costIn (e.edit j)+1+z.rear+(m+(rows.length + off p j)) := by
    change rows.length + off e.dest 5 - off e.dest j + off p j - 1 + 1 = _
    have := inventory.1
    unfold m
    omega
  have v0 : Valid z (costIn (e.edit j)) (changeAt (e.edit j)) := laneValid _ _ _ _ _
  have s0 := v0.bypass k
  rw [b0] at s0
  refine ⟨?_,?_⟩
  · rw [show off e.dest 5 - off e.dest j =
      width e.dest j + (off e.dest 5-off e.dest (j+1)) by omega]
    exact Digits.skipBoth s0 g.1
  intro x low high
  by_cases a : x=j
  · subst x
    rw [Nat.sub_self]
    exact (v0.reach k b1).after g.1
  have b := increasing e.dest (show j+1 ≤ x by omega)
  rw [show off e.dest x - off e.dest j =
    width e.dest j + (off e.dest x - off e.dest (j+1)) by omega]
  exact (g.2 x (by omega) high).before s0

theorem columns (p : Phase) (e : Action) (gap : Nat) (f : WideEnough e)
    (k : j+n=5) (g : Sheet ((List.range' j n).map (stepPacket p e gap)) w) :
    ∃ a b, w=a++b ∧ Blank (if j=0 then gap else 0) a ∧ Span p e j b := by
  induction n generalizing j w with
  | zero =>
    have a : j=5 := by omega
    subst j
    cases g
    refine ⟨[],[],rfl,.nil,?_⟩
    rw [Span,Nat.sub_self]
    exact ⟨by intro _ _ _ _ h; exact h,by intro i h t; omega⟩
  | succ n ih =>
    rw [List.range'_succ,List.map_cons] at g
    cases g with
    | @cons _ _ u v i a c rest =>
      obtain ⟨x,y,rfl,d,b⟩ := ih (by omega) rest
      rw [ite_eq_right (Nat.succ_ne_zero j)] at d
      have z := blankZero d
      subst x
      rw [List.nil_append]
      exact ⟨_,_,rfl,a,prepend p e gap f (by omega) c b⟩

#print axioms Fixed50.Reserves.packed
#print axioms Fixed50.Reserves.raw
#print axioms Fixed50.Reserves.columns
#print axioms Fixed50.Reserves.room
end Fixed50.Reserves
