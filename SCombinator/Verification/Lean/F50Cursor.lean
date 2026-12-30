import F50Snapshot
import F50Simulation

/- Faithfulness at a common physical cursor. The hidden logical histories,
   protected suffixes, and intermediate implementations of both stacks need
   not be equal. The left continuation is used only as a separating test. -/
namespace Fixed50.Cursor
open Bare Bare.Tree Relay Physical Boundaries
open Fixed50.Snapshot (Same)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s t : Config} {a z : Tree} {d : List Line}

theorem carrier (h : Trial.Memory s z) (k : Trial.Memory t z) : Same s t := by
  obtain ⟨_,u,f⟩ := h
  obtain ⟨_,v,g⟩ := k
  have p := Safety.prog rows
  exact Snapshot.same (ProbeExit.compatible p p f g) (Snapshot.fits u) (Snapshot.fits v)

theorem recover (h : Simulation.At d s a) (k : Simulation.At d t a) : s = t := by
  obtain ⟨z,l,m,j,_,g⟩ := h
  obtain ⟨z',l',m',j',_,g'⟩ := k
  have e : Start.request z = Start.request z' ∧ l = l' :=
    ProbeExit.spine (a:=program d) (g.symm.trans g')
  obtain ⟨u,rfl⟩ := e
  have v : z = z' := (app.inj u).2
  subst z'
  exact Snapshot.extensional (carrier m m')
    ((Lock.stable j.1 (Free.same _)).symm.trans (Lock.stable j'.1 (Free.same _)))

def fn : Tree → Tree
  | .app u _ => u
  | .S => .S
def arg : Tree → Tree
  | .app _ v => v
  | .S => .S

/-- Left inverse for the saved continuation inside one physical line. -/
def unsave (x : Tree) :=
  let saved := arg (arg (arg (fn x)))
  let body := arg (arg (arg saved))
  arg (arg (fn body))

theorem unsaveLine (q h p : Tree) : unsave (Compile.line q h p) = p := rfl

theorem depth {u v : List Line} (h : program u = program v) : u.length = v.length := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v => cases h
  | cons i u ih =>
    cases v with
    | nil => cases h
    | cons j v =>
      have f : program u = program v := congrArg unsave h
      exact congrArg Nat.succ (ih f)

def leading (x : Tree) := Contract.chain S ((args x []).take 2)
theorem readLeading (i : Line) (u : List Line) (v : Tree) (r : List Tree) :
    leading (Safety.cursor (i::u) v r) = program (i::u) := by
  rw [leading,Safety.cursor,Contract.argsChain]
  rfl

theorem flatEnd (v : Tree) (r : List Tree) :
    Growth.third (Safety.cursor [] v r) = S := by
  rw [Growth.third,Safety.cursor,Contract.argsChain]
  rfl
theorem wideLine (i : Line) (u : List Line) (v : Tree) (r : List Tree) :
    Growth.third (Safety.cursor (i::u) v r) = Start.request v := by
  rw [Growth.third,Safety.cursor,Contract.argsChain]
  rfl

theorem depthAt {u v : List Line} {x y : Tree} {l r : List Tree}
    (h : Safety.cursor u x l = Safety.cursor v y r) : u.length = v.length := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v =>
      have k := congrArg Growth.third h
      rw [flatEnd,wideLine] at k
      cases k
  | cons i u =>
    cases v with
    | nil =>
      have k := congrArg Growth.third h
      rw [flatEnd,wideLine] at k
      cases k
    | cons j v =>
      have k := congrArg leading h
      rw [readLeading,readLeading] at k
      exact depth k

/-- At genuine suffix positions the whole logical state and the position
    are determined by the unannotated term. There is no assumption of
    injectivity for arbitrary rows, arbitrary stacks or free residues. -/
theorem faithful {u v p q : List Line} (f : rows = p ++ u) (g : rows = q ++ v)
    (h : Simulation.At u s a) (k : Simulation.At v t a) : u = v ∧ s = t := by
  have n : u.length = v.length := by
    obtain ⟨_,_,_,_,_,e⟩ := h
    obtain ⟨_,_,_,_,_,e'⟩ := k
    exact depthAt (e.symm.trans e')
  have j := congrArg List.length (f.symm.trans g)
  simp only [List.length_append] at j
  have m : p.length = q.length := by omega
  have d := congrArg (List.drop p.length) (f.symm.trans g)
  rw [List.drop_left,m,List.drop_left] at d
  subst v
  exact ⟨rfl,recover h k⟩

#print axioms Fixed50.Cursor.unsaveLine
#print axioms Fixed50.Cursor.depth
#print axioms Fixed50.Cursor.readLeading
#print axioms Fixed50.Cursor.flatEnd
#print axioms Fixed50.Cursor.wideLine
#print axioms Fixed50.Cursor.depthAt
#print axioms Fixed50.Cursor.faithful
#print axioms Fixed50.Cursor.carrier
#print axioms Fixed50.Cursor.recover
end Fixed50.Cursor
