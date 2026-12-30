import F50Cursor

/- A descending diagnostic on the *right argument alone*. It reads the
   program suffix saved by real successes, not the ledger on the outer
   spine. Arbitrary terms are outside the accuracy claim. -/
namespace Fixed50.Strip
open Bare Bare.Tree Relay Physical Engine
open Fixed50.Cursor (arg fn unsave)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def pending : Nat → Tree → Nat
  | 0,_ => 0
  | n+1, app (app S u) v => pending n (unsave (app (app S u) v)) + 1
  | _+1,_ => 0

theorem suffixLength (l : List Line) (n : Nat) (h : l.length ≤ n) :
    pending n (program l) = l.length := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons i l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      change pending n (program l) + 1 = l.length + 1
      exact congrArg Nat.succ (ih n (Nat.le_of_succ_le_succ h))

def unslot (saved : Tree) := arg (arg (fn (arg (arg (arg saved)))))
theorem unslotSave (q : Tree) : unslot (Compile.save q) = q := rfl
def owner (saved : Tree) : Line :=
  let n := pending rows.length (unslot saved)
  rows[rows.length - (n+1)]?.getD .separate

variable {a l : List Line} {i : Line}
theorem atIndex (h : rows = a ++ i::l) : rows[a.length]? = some i := by
  rw [h,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl

theorem origin (h : rows = a ++ i::l) : owner (Compile.save (program l)) = i := by
  have d : l.length ≤ rows.length := by
    rw [h,List.length_append,List.length_cons]
    omega
  change rows[rows.length - (pending rows.length (unslot (Compile.save (program l)))+1)]?.getD
    Line.separate = i
  rw [unslotSave,suffixLength l rows.length d]
  change rows[address l]?.getD Line.separate = i
  rw [position h,atIndex h]; rfl

structure Account where
  base : Tree
  ids : List Nat
  out : Word

def extend (r : Account) (i : Line) : Account :=
  ⟨r.base,r.ids ++ [i.tag],Ledger.word (Safety.metadata i) true r.out⟩

/-- Only one recursive child per layer. The order of the two ret cases
    matters. A failed trial keeps the old carrier and ignores the
    entire speculative writer. -/
def read : Tree → Account
  | app (app S (app (app S S) z)) (app (app S S) _) => read z
  | app (app S (app (app S S) (app saved (app S (app (app S S) z))))) _ =>
      extend (read z) (owner saved)
  | app (app S (app S _)) (app _ (app S z)) => read z
  | app (app S (app (app S (app _ _)) z)) _ => read z
  | app (app (app S S) z) (app (app (app S S) _) _) => read z
  | app (app (app S S) _) (app (app S S) b) => ⟨b,[],[]⟩
  | _ => ⟨S,[],[]⟩

theorem root (w : Word) : read (Safety.firstArg w) = ⟨Safety.body w,[],[]⟩ := rfl
theorem dropped (z y : Tree) : read (bridge z y) = read z := rfl
theorem installed (h z : Tree) : read (Input.cell h z) = read z := rfl
theorem left (u z : Tree) : read (view u (t z)) = read z := rfl
theorem right (u z : Tree) : read (view u (d z)) = read z := rfl
theorem peek (u z : Tree) : read (view u (e z)) = read z := rfl
theorem paid (h : rows = a ++ i::l) (z x : Tree) :
    read (ret (Y (program l) z) (rho controller x)) = extend (read z) i := by
  change extend (read z) (owner (Compile.save (program l))) = _
  rw [origin h]

#print axioms Fixed50.Strip.suffixLength
#print axioms Fixed50.Strip.unslotSave
#print axioms Fixed50.Strip.atIndex
#print axioms Fixed50.Strip.origin
#print axioms Fixed50.Strip.root
#print axioms Fixed50.Strip.dropped
#print axioms Fixed50.Strip.installed
#print axioms Fixed50.Strip.left
#print axioms Fixed50.Strip.right
#print axioms Fixed50.Strip.peek
#print axioms Fixed50.Strip.paid
end Fixed50.Strip
