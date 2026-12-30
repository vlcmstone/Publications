import OutputGuard
namespace ReadoutH
open Bare Bare.Tree OutputGuard LeftmostH
def bitTag (b : Bool) := app M (if b then app S T else T)
def record (b : Bool) (x : Tree) := app (bitTag b) x
def test : Tree → Option Bool
 | app (app (app (app (app S S) S) S) (app S S))
    (app _ (app (app S (app _ _)) _)) => some false
 | app (app (app (app (app S S) S) S) (app S (app S S)))
    (app _ (app (app S (app _ _)) _)) => some true
 | _ => none
def s (y : Tree) := app S (app T y)
def d (z : Tree) := app S (app (app S (app S T)) z)
def miss (y z : Tree) := app (s y) (app T z)
def hit (y p z : Tree) := app (s y) (app (app S (app (s p) (d S))) (d z))
def emit (a : Tree) := (test a).toList
def out : Tree → List Bool
 | S => []
 | app a b => emit b ++ out a
theorem missed (b : Bool) (y z : Tree) : test (record b (miss y z)) = none := by cases b <;> rfl
theorem wrote (b : Bool) (y p z : Tree) : test (record b (hit y p z)) = some b := by cases b <;> rfl
theorem wrap (w : Tree) (b : Bool) (u : Tree) (r : List Tree) :
 L (Contract.chain (app (app (app S w) (bitTag b)) u) r) =
 some (Contract.chain (app (app w u) (record b u)) r) :=
 carry _ _ (by simp [ar]) rfl r
inductive Deposits : List Tree → List Bool → Prop where
 | nil : Deposits [] []
 | ignore {r w} (t) : test t = none → Deposits r w → Deposits (t::r) w
 | success {r w} (b y p z) : Deposits r w →
    Deposits (record b (hit y p z)::r) (w++[b])
theorem read {r w} (h : Deposits r w) (a : Tree) :
 out (Contract.chain a r) = w ++ out a := by
 induction h generalizing a with
 | nil => rfl
 | @ignore r w t e _ ih =>
   change out (Contract.chain (app a t) r) = _
   rw [ih,out];simp [emit,e]
 | @success r w b y p z _ ih =>
   change out (Contract.chain (app a (record b (hit y p z))) r) = _
   rw [ih,out];simp [emit,wrote]
theorem decoded {r w} (h : Deposits r w) :
 out (Contract.chain J r) = w ∧ D (Contract.chain J r) = .yes ∧
 ∀ i, ∃ b, iter (Contract.chain J r) (i+1) = some b ∧ D b = .dead := by
 rw [read h,show out J = [] from rfl,List.append_nil]
 exact ⟨rfl,unique r⟩
def frame : List Bool → List Bool
 | [] => [false]
 | b::w => true :: b :: frame w
def parse : List Bool → Option (List Bool)
 | false::_ => some []
 | true::b::r => (parse r).map (List.cons b)
 | _ => none
theorem prefixCode (x r : List Bool) : parse (frame x ++ r) = some x := by
 induction x with
 | nil => rfl
 | cons b x ih => simp [frame,parse,ih]
theorem width (x : List Bool) : (frame x).length = 2*x.length+1 := by
 induction x <;> simp_all [frame] <;> omega
#print axioms decoded
#print axioms wrap
#print axioms missed
#print axioms prefixCode
end ReadoutH
