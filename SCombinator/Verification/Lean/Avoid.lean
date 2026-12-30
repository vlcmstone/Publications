import Free
namespace Free
open Bare Bare.Tree LeftmostH OutputGuard
variable {a b : Tree}
def good : Tree → Prop
 | S => True
 | app x y => good x ∧ good y ∧ (y=S → ar x < 2)
theorem closedGood (e : Step a b) (h : good a) : good b := by
 induction e with
 | here f g x =>
   simp only [good,ar] at h ⊢
   grind
 | left _ e ih =>
   refine ⟨ih h.1,h.2.1,fun v => ?_⟩
   have b := h.2.2 v
   rw [deficient e (by omega)]; exact b
 | right _ e ih =>
   exact ⟨h.1,ih h.2.1,fun v => by cases e <;> contradiction⟩
theorem avoids (h : good a) : D a ≠ .yes := by
 intro u
 obtain ⟨r,rfl⟩ := (Contract.yes _).mp u
 have sub (x : Tree) (r : List Tree) (v : good (Contract.chain x r)) : good x := by
   induction r generalizing x with
   | nil => exact v
   | cons y r ih => exact (ih (app x y) v).1
 have t := (sub _ r h).2.2 rfl
 simp [ar] at t
theorem forever (h : good a) (p : Path a b) : D b ≠ .yes := by
 induction p with
 | nil => exact avoids h
 | more e _ ih => exact ih (closedGood e h)

open LogProof
def finish : Head45.Term → Tree
 | .S => S
 | .atom _ => app T T
 | .ap x y => app (finish x) (finish y)
theorem purge (x : Head45.Term) :
 Path (strip (Seal145.close x)) (finish x) := by
 induction x with
 | S => exact .nil _
 | atom => exact .more (.here S S S) (.nil _)
 | ap _ _ p q => exact p.pair q
theorem cleanEnd {x : Head45.Term} (h : Ok x) : good (finish x) := by
 induction h with
 | leaf | hole | one => simp [finish,T,good,ar]
 | two _ ih => simp [finish,good,ih,ar]
 | @app f g _ _ ne i j =>
   exact ⟨i,j,by cases g <;> simp_all [finish,T]⟩

open Stride
theorem rawOK {d} (r : Table d) (vs : List (Update d)) : Ok (raw r vs) := by
 have b : code (fun _ => none) r = Stride.ctrl r := by
   induction r with
   | nil => rfl
   | cons x r ih => cases x; rw [code,Stride.ctrl,ih]; rfl
 have a := bootOK (fun _ => none) r vs
 unfold boot at a
 rw [b] at a
 exact a

inductive Miss : Tree → Tree → Prop where
 | nil {x} : D x ≠ .yes → Miss x x
 | more {x y z} : D x ≠ .yes → Step x y → Miss y z → Miss x z
theorem hidden (f : Tree) (d : D f = .dead) (p : Path a b) :
 Miss (app f a) (app f b) := by
 induction p with
 | nil => exact .nil (by rw [D,d]; cases D _ <;> simp [join])
 | more e _ ih => exact .more (by rw [D,d]; cases D _ <;> simp [join]) (.right _ e) ih

theorem obstruction {d} (r : Table d) (vs : List (Update d)) :
 ∃ y, Miss (strip (Stride.encode r vs)) y ∧ ∀ z, Path y z → D z ≠ .yes := by
 refine ⟨finish (raw r vs),?_,fun _ => forever (cleanEnd (rawOK r vs))⟩
 exact hidden (strip (Seal145.close Head45.o)) rfl (purge (Head45.Term.ap
   (Head45.t (.ap .S (Stride.ctrl r))) (Head45.t (Routes60.cells (mem vs) (Bank49.cap (Stride.ctrl r) .S)))))
#print axioms obstruction
end Free