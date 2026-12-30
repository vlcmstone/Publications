import F50Size

/- Measure a compiled line with a variable continuation. The closed
   certificates can then be checked without reducing the 50-fold tail. -/
namespace Fixed50.Physical.Measure
open Bare Bare.Tree OutputGuard Relay Input
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

abbrev Dim := Nat × Nat
def joinD (a b : Dim) : Dim := (a.1+b.1+1,max a.2 b.2 + 1)
noncomputable section
def dim : Tree → Dim :=
  Tree.rec (motive:=fun _ => Dim) (1,0) (fun _ _ l r => joinD l r)

theorem application (t u : Tree) : dim (app t u) = joinD (dim t) (dim u) := rfl
theorem correct (t : Tree) : dim t = (SizeH.nodes t,height t) := by
  induction t with
  | S => rfl
  | app t u a b => rw [application,a,b,SizeH.nodes,height]; rfl

def up (x : Dim) := joinD (dim S) x
def add (x y : Dim) := joinD (up (up x)) y
def save (d : Dim) := joinD (dim (app S (U T))) (up (up (add d (dim T))))
def line (q h t : Dim) :=
  add (add (add (add (add q (joinD (dim Orientation.W) (up (up h))))
    (dim S)) (dim T)) (save t)) (dim S)
theorem lineDim (q h t : Tree) : dim (Compile.line q h t) = line (dim q) (dim h) (dim t) := rfl

def rowAt (j : Nat) := (rows[j]?).getD Line.separate
def prepend (j : Nat) (d : Dim) :=
  let i := rowAt j
  line (dim (question i j)) (dim (stamp i (pen i))) d
def suffixDim (j : Nat) (d : Dim) := dim (program (rows.drop j)) = d

theorem inductiveStep {j : Nat} {d r : Dim} (lo : j < rows.length)
    (tail : suffixDim (j+1) d) (localEq : prepend j d = r) : suffixDim j r := by
  have cut : rows.drop j = rowAt j :: rows.drop (j+1) := by
    rw [rowAt,List.getElem?_eq_getElem lo,Option.getD_some]
    exact List.drop_eq_getElem_cons lo
  have f : rows = rows.take j ++ rowAt j :: rows.drop (j+1) := by
    rw [← cut,List.take_append_drop]
  have pos := position f
  rw [List.length_take,Nat.min_eq_left lo.le] at pos
  unfold suffixDim at tail ⊢
  rw [cut,program,lineDim,tail,pos]
  exact localEq

def loadD (l : List Tree) (d : Dim) :=
  l.foldr (fun a z => joinD (dim (D3 a)) (joinD (dim T) (up z))) d
theorem loadDim (l : List Tree) (t : Tree) : dim (load l t) = loadD l (dim t) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change dim (app (D3 a) (app T (app S (load l t)))) = _
    rw [application,application,application,ih]
    rfl

def foot (p : Dim) := joinD (dim Orientation.ds)
  (up (joinD (up (joinD (dim T) p)) (dim Orientation.ds)))
def bottom (p : Dim) := loadD back (foot p)
def shell (p x : Dim) :=
  let ctl := joinD (dim (app S (app S BinaryShell.A))) (joinD (dim T) (up p))
  joinD (joinD (up ctl) (dim (Boot.marker 0))) (joinD (dim T) (loadD front x))

theorem bottomDim : dim Z = bottom (dim controller) := by
  unfold Z
  rw [loadDim]
  rfl
theorem shellDim (x : Tree) : dim (outer x) = shell (dim controller) (dim x) := by
  unfold outer Boot.seed BinaryShell.data
  rw [application,application (t:=T),loadDim]
  rfl

end
#print axioms Fixed50.Physical.Measure.correct
#print axioms Fixed50.Physical.Measure.lineDim
#print axioms Fixed50.Physical.Measure.inductiveStep
#print axioms Fixed50.Physical.Measure.loadDim
#print axioms Fixed50.Physical.Measure.bottomDim
#print axioms Fixed50.Physical.Measure.shellDim
end Fixed50.Physical.Measure
