import RelayLayout
import RelayPreserve

/- Exact left inverse of the raw input layout on every free descendant.
   No table parameter, step bound or evaluation oracle in the reader. -/
namespace Relay.Extract
open Bare Bare.Tree OutputGuard Input Blocks
open Compile (data romEnd internal)
open Search (Bits)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def cells : Tree → List Tree
  | app (app S (app S (app S a))) (app (app S S) (app S t)) =>
    if t=S then [] else a::cells t
  | _ => []

theorem loadNe (xs : List Tree) {t : Tree} (h : t ≠ S) : load xs t ≠ S := by
  cases xs
  · exact h
  · intro e; cases e

theorem cellsLoad (xs : List Tree) {t : Tree} (h : t ≠ S) :
    cells (load xs t) = xs ++ cells t := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change cells (app (app S (app S (app S a))) (app (app S S) (app S (load xs t)))) = _
    rw [cells,ite_eq_right (loadNe xs h),ih]
    rfl

def peel : Tree → Option Tree
  | app (app S S) t => some t
  | _ => none
def memory (t : Tree) : Option Tree :=
  match (args t []).reverse with
  | [] => none
  | a::ys =>
    if ys.length=2 then peel a
    else if 3 ≤ ys.length then
      match a with
      | app m b => if m=Boot.marker 0 then peel b else none
      | _ => none
    else none

theorem direct {t u : Tree} {ys : List Tree} (h : ys.length=2)
    (e : args t []=ys++[BinaryShell.data u]) : memory t = some u := by
  simp [memory,e,h,peel,BinaryShell.data,T]
theorem padded {t u : Tree} {ys : List Tree} (h : 3≤ys.length)
    (e : args t []=ys++[Boot.pad u]) : memory t = some u := by
  have g : ys.length ≠ 2 := by omega
  simp [memory,e,g,h,Boot.pad,Boot.tail,peel,BinaryShell.data,T]

def read (v : Version) (n : Nat) (t : Tree) : Option (Nat × Bits) :=
  (memory t).bind fun b => body v n (cells b)

theorem capNe {x cap : Tree} (p : Free.Path (Orientation.bottom x) cap) : cap ≠ S := by
  intro e
  have g : Orientation.bottom x = S := Free.reflex p e
  cases g

theorem recover (v : Version) (n : Nat) (r w : Bits) (t : Tree)
    (bounds : Trailer.Allowed n r.length) (z : Trailer.state n r < n)
    (c : Tree) (shape : ∃ (ys : List Tree) (cap : Tree), Free.Path (Orientation.bottom c) cap ∧
      let u := load (data v r w) cap
      (ys.length=2 ∧ args t []=ys++[BinaryShell.data u]) ∨
      (3≤ys.length ∧ args t []=ys++[Boot.pad u])) :
    read v n t = some (Trailer.state n r,w) := by
  obtain ⟨ys,cap,d,e⟩ := shape
  have b : memory t = some (load (data v r w) cap) := by
    rcases e with ⟨l,a⟩|⟨l,a⟩
    · exact direct l a
    · exact padded l a
  rw [read,b,Option.bind_some,cellsLoad _ (capNe d)]
  exact decode v n r w (cells cap) bounds z

theorem physical (v : Version) {n : Nat} (p : Fin n) (M : ROM.Machine n)
    (w : Bits) (t : Tree)
    (h : Free.Path (Compile.machine v (Cycle.image p M (trailer p)) w) t) :
    read v n t = some (p.val,w) := by
  have z : Trailer.state n (Cycle.image p M (trailer p)) < n := by
    rw [Trailer.read]
    exact p.isLt
  have g := recover v n (Cycle.image p M (trailer p)) w t (Trailer.bounds p M)
    z (Compile.controller v) (Preserve.physical v p M (trailer p) w t h)
  exact g.trans (congrArg (fun q => some (q,w)) (Trailer.read p M))

#print axioms Relay.Extract.recover
#print axioms Relay.Extract.cellsLoad
#print axioms Relay.Extract.direct
#print axioms Relay.Extract.padded
#print axioms Relay.Extract.physical
end Relay.Extract
