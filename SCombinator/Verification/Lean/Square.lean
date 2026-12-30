import Embed
import Init.Data.Nat.Sqrt.Lemmas
namespace Grid
open Asm Stride
set_option maxHeartbeats 3000000
def chunks (c : Nat) : Nat → List Bool → List (List Bool)
 | 0,_ => []
 | r+1,w => w.take c :: chunks c r (w.drop c)
theorem tile (c r : Nat) (w : List Bool) (e : w.length = r*c) :
 (chunks c r w).length = r ∧ (chunks c r w).flatten = w ∧
 ∀ v ∈ chunks c r w, v.length = c := by
 induction r generalizing w with
 | zero => simp at e; simp [chunks,e]
 | succ r ih =>
   rw [Nat.succ_mul] at e
   obtain ⟨a,b,d⟩ := ih (w.drop c) (by simp [e])
   rw [chunks,List.length_cons,a,List.flatten_cons,b,List.take_append_drop]
   refine ⟨rfl,rfl,?_⟩
   intro v h
   rcases List.mem_cons.mp h with rfl|g
   · rw [List.length_take]; omega
   exact d v g

variable {n r c : Nat}
def grid (Q : RM.Program n 3) (q : Fin n) (l : List (List Bool)) : Plan n r c :=
 ⟨Q,q,fun i j => ((l[i.val]?.getD [])[j.val]?).getD false⟩
def tree (A : Plan n r c) :=
 Matrix.seed (code (machine A)) (idx (machine A).pc (.row (zero r)),fun _ => 0)

theorem correct (Q : RM.Program n 3) (q : Fin n) (w : List Bool) (p : Nat)
 (l : List (List Bool)) (len : l.length=r) (width : ∀ v ∈ l, v.length=c)
 (eq : l.flatten = List.replicate p false ++ w.reverse) :
 RM.Halts Q (q,Tape.reg true 0 (Tape.number w) 0) ↔
 ∃ i y, Bare.orbit (tree (grid (r:=r) (c:=c) Q q l)) i = some y ∧ Bare.D y = .yes := by
 let A : Plan n r c := grid Q q l
 have b := loop A (zero r) 0 l (by simp [zero,len]) width (by
   intro j _ k; simp [A,grid,zero])
 rw [← Block.sequential,Block.loads l w p eq] at b
 have z : blank r c 0 = (fun _ => 0) := by
   funext i; cases i <;> simp [blank,st,off]
 have u : blank r c (Tape.number w) = copy (Tape.reg true 0 (Tape.number w) 0) := by
   funext i
   cases i with
   | base j => rcases Tape.cases3 j with h|h|h <;> subst j <;> rfl
   | _ => rfl
 rw [u,z] at b
 exact ((oldH A (q,Tape.reg true 0 (Tape.number w) 0)).symm.trans b.symm).trans
   (Matrix.exact (code (machine A)) _)

def side (w : List Bool) := Nat.sqrt w.length + 1
def square (w : List Bool) :=
 let d := side w
 chunks d d (List.replicate (d*d-w.length) false ++ w.reverse)
def plan (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 Plan (Tape.size n) (side x.tail) (side x.tail) :=
 grid (Tape.prog T) (Tape.entry p (Tape.top x)) (square x.tail)
def encode (T : Tape.TM n) (p : Fin n) (x : List Bool) := tree (plan T p x)

theorem head (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 Tape.stops T (Contract.input p x) ↔
 ∃ i y, Bare.orbit (encode T p x) i = some y ∧ Bare.D y = .yes := by
 let d := side x.tail
 have u : x.tail.length < d*d := Nat.lt_succ_sqrt _
 obtain ⟨a,b,g⟩ := tile d d (List.replicate (d*d-x.tail.length) false ++ x.tail.reverse)
    (by rw [List.length_append,List.length_replicate,List.length_reverse]; omega)
 exact (Iff.intro (Tape.fromTM (Contract.input p x)) (Tape.toTM (Contract.input p x))).trans
   (correct (Tape.prog T) (Tape.entry p (Tape.top x)) x.tail _ (square x.tail) a g b)

theorem bound (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 SizeH.nodes (encode T p x) ≤ 2196*(88*n+18*Nat.sqrt x.tail.length+38)^3 := by
 let A := plan T p x
 have b := rows (machine A)
 change (Matrix.program (code (machine A))).length ≤
   2*(pcs (Tape.size n) (side x.tail) (side x.tail)).xs.length at b
 rw [count] at b
 have e := SizeH.labels n
 have z : 2*(Tape.size n + 2*(side x.tail+1)+7*(side x.tail+1))+2 ≤ 88*n+18*Nat.sqrt x.tail.length+38 := by unfold side; omega
 exact Nat.le_trans (Matrix.size (code (machine A)) (idx (machine A).pc (.row (zero _))))
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_trans (Nat.add_le_add_right b 2) z) _))
theorem all (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 let a := encode T p x
 let R := Tape.stops T (Contract.input p x)
 SizeH.nodes a ≤ 2196*(88*n+18*Nat.sqrt x.tail.length+38)^3 ∧
 (R ↔ ∃ i y, Bare.orbit a i = some y ∧ Bare.D y = .yes) ∧
 (R ↔ ∃ i y, LeftmostH.iter a i = some y ∧ Bare.D y = .yes) ∧
 (R ↔ ∃ y, Free.Path a y ∧ Bare.D y = .yes) := by
 have b := head T p x
 exact ⟨bound T p x,b,b.trans (LeftmostH.equivalence _),b.trans (Free.arbitrary _).symm⟩
#print axioms all
#check all
end Grid
