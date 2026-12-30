import BinaryLift

/- One additional head step in Relay. The witness below consumes a hypothesis
   for the actual five-stack core. No implementation of that hypothesis here. -/
namespace Relay.Boot
open Bare Bare.Tree OutputGuard LeftmostH Free Contract Beacon
open LogProof (Dup)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def tower : Nat → Tree
 | 0 => S
 | i+1 => app S (tower i)
def key (i : Nat) : Tree := app (app S (app (app S (tower (25+i))) S)) S
def marker (i : Nat) : Tree := app S (key i)
def tail (i : Nat) (x : Tree) := app (marker i) x
def seed (p r : Tree) :=
  app (app (app S (BinaryShell.program p)) (marker 0)) (BinaryShell.data r)

theorem towerHard (n : Nat) : Lock.hard (tower n) := by
  induction n with
  | zero => exact Lock.leaf
  | succ _ ih => exact Lock.one ih
theorem rigid (i : Nat) : Lock.hard (key i) :=
  Lock.two (Lock.two (towerHard _))
theorem separate (i : Nat) (b : Bool) : marker i ≠ Lock.tag b := by
  intro e
  have v := (app.inj (app.inj (app.inj (app.inj (app.inj e).2).1).2).1).2
  change tower (25+i) = (if b then app S T else S) at v
  rw [Nat.add_comm] at v
  cases b <;> cases v
theorem noMark (i : Nat) (x : Tree) : tail i x ≠ flag := by
  intro e
  have v : marker i = S := (app.inj e).1
  cases v
theorem silent (i : Nat) (x t : Tree) (g : Path (tail i x) t) :
    Lock.check t = none ∧ t ≠ flag := by
  unfold tail marker at g
  obtain ⟨a,b,rfl,h,_⟩ := Shield.pair g
  have j : a = key i := by
    cases h with
    | nil => rfl
    | more s _ => exact ((rigid i).1 _ s).elim
  subst a
  exact ⟨Lock.skip (show Lock.plain (tail i b) from separate i), noMark i b⟩

theorem appendNotes {l w} (g : Beacon.Notes l w) (i : Nat) (x : Tree) :
    Beacon.Notes (l ++ [tail i x]) w := by
  constructor
  · have m := g.1
    clear g
    induction m with
    | nil => exact .admin _ (fun t h => (silent i x t h).1) .nil
    | live b y k z _ ih => exact .live b y k z ih
    | skip b y z _ ih => exact .skip b y z ih
    | admin a h _ ih => exact .admin a h ih
  · simpa [noMark,Ne.symm (noMark i x)] using g.2

open BinaryShell (data program core)
def pad (r : Tree) := tail 0 (data r)
theorem init (p r : Tree) :
    Beacon.Trace 1 (seed p r) (app (BinaryShell.seed p r) (pad r)) := by
  refine .step ⟨?_,?_,?_⟩ rfl (.nil _) <;>
    simp [seed,program,BinaryShell.top,BinaryShell.A,F,data,flag,Lock.tag,On,Dup,args,D,join,T]
theorem liftTrace {p r b n} (g : Beacon.Trace n (BinaryShell.seed p r) b) (h : 3 ≤ ar b) :
    Beacon.Trace (1+n) (seed p r) (app b (pad r)) :=
  (init p r).comp (BinaryShell.extend g h (by simp [tail]) (noMark _ _)).2
theorem liftGoal {p r w} (g : Goal (BinaryShell.seed p r) w) : Goal (seed p r) w := by
  obtain ⟨n,l,k,t⟩ := g
  refine ⟨1+n,l++[pad r],appendNotes k 0 (data r),?_⟩
  rw [← List.cons_append,chainAppend]
  exact liftTrace t (high (suffixOn (by decide : 3 ≤ ar J) l))
theorem source {p r R} (h : BinaryLift.Source (BinaryShell.core p r) R) :
    BinaryLift.Source (seed p r) R := by
  have g := BinaryLift.lift h
  refine ⟨fun _ a => liftGoal (g.success _ a),?_⟩
  intro v i
  obtain ⟨n,b,e,k,d⟩ := g.divergence v i
  exact ⟨_,_,by show i < 1+n; omega,liftTrace k d,by rw [ar]; omega⟩
theorem certificate {p r R} (h : BinaryLift.Source (BinaryShell.core p r) R) :
    Beacon.Cert (seed p r) R := BinaryLift.cert (source h)

#print axioms Relay.Boot.separate
#print axioms Relay.Boot.silent
#print axioms Relay.Boot.appendNotes
#print axioms Relay.Boot.init
#print axioms Relay.Boot.source
#print axioms Relay.Boot.certificate
end Relay.Boot
