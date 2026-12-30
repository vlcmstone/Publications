import BeaconOnce

namespace BinaryShell
open Bare Bare.Tree OutputGuard LeftmostH Free Contract Beacon
open LogProof (Dup)
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
variable {p r a b c x y : Tree} {l : List Tree} {w : List Bool} {n : Nat}
def A := app (app S F) T
def top (p : Tree) := app T (app S p)
def data (r : Tree) := app T r
def firstArg (p r : Tree) := app (top p) (data r)
def core (p r : Tree) := app A (firstArg p r)
def residue (p r : Tree) := app (data r) (firstArg p r)
def program (p : Tree) := app (app S (app S A)) (top p)
def seed (p r : Tree) := app (program p) (data r)
def mid (p r : Tree) := app (app (app S A) (data r)) (firstArg p r)
theorem startup (p r : Tree) :
    H (seed p r) = some (mid p r) ∧
    H (mid p r) = some (app (core p r) (residue p r)) := ⟨rfl,rfl⟩
theorem noMark (p r : Tree) : residue p r ≠ flag := by
  simp [residue,flag,data,T,Lock.tag]

/-- The suffix cannot become an output note, even after arbitrary internal steps. -/
theorem silent (p r : Tree) (x : Tree) (g : Path (residue p r) x) :
    Lock.check x = none := by
  apply Lock.skip
  rcases Cone.splitPath g with e|⟨t,h,v⟩
  · have u : chain S (args x []) = x := build x []
    generalize args x [] = xs at u e
    simp only [residue,data,T,args] at e
    cases e with
    | cons h e =>
      cases e with
      | cons _ e =>
        cases e with
        | cons _ e => cases e; rw [← u]; intro i h; cases h
  · change some (app (app S (firstArg p r)) (app r (firstArg p r))) = some t at h
    cases h
    obtain ⟨a,b,rfl,e,_⟩ := Shield.pair v
    intro i f
    have eq : a = Lock.key i := (app.inj f).2
    have back {u z : Tree} (v : Path u z) (e : z = Lock.key i) : u = Lock.key i := by
      induction v with
      | nil => exact e
      | more a _ ih => have t := ih e; subst_vars; exact ((Lock.hk i).2 _ a).elim
    have k := back e eq
    cases k

theorem appendNotes (g : Beacon.Notes l w) (p r : Tree) :
    Beacon.Notes (l++[residue p r]) w := by
  constructor
  · have m := g.1
    clear g
    induction m with
    | nil => exact .admin _ (silent p r) .nil
    | live b y k z _ ih => exact .live b y k z ih
    | skip b y z _ ih => exact .skip b y z ih
    | admin a h _ ih => exact .admin a h ih
  · simpa [noMark,Ne.symm (noMark p r)] using g.2

theorem boot (p r : Tree) : Trace 2 (seed p r) (app (core p r) (residue p r)) := by
  refine .step ⟨?_,?_,?_⟩ (t:=mid p r) rfl
    (.step ⟨?_,?_,?_⟩ rfl (.nil _)) <;>
      simp [seed,mid,A,program,data,top,firstArg,flag,Lock.tag,On,Dup,args,D,join,T,F]

theorem argCat (a : Tree) (l r : List Tree) : args a (l++r) = args a l ++ r := by
  induction a generalizing l with
  | S => rfl
  | app _ _ ih _ => exact ih (_::l)
theorem dupBack (e : Dup (app a x)) (h : x ≠ S) : Dup a := by
  obtain ⟨f,g,r,v⟩ := e
  change args a ([]++[x]) = _ at v
  rw [argCat] at v
  unfold Dup
  generalize args a [] = w at v ⊢
  match w with
  | [] | [_] | [_,_] => simp_all
  | i::j::k::s => simp_all

theorem extend (g : Trace n a b) (h : 3 ≤ ar b) (u : x ≠ S) (v : x ≠ flag) :
    3 ≤ ar a ∧ Trace n (app a x) (app b x) := by
  induction g with
  | nil => exact ⟨h,.nil _⟩
  | @step n s t z e f _ ih =>
    obtain ⟨d,k⟩ := ih h
    have a : 3 ≤ ar s := by
      apply Nat.le_of_not_gt; intro l
      rw [deficient (sound f) l] at d
      omega
    refine ⟨a,.step ⟨?_,fun h => e.2.1 (dupBack h u),?_⟩ (carry _ _ a f [x]) k⟩
    · have off : D x ≠ .s := fun h => u ((leaf x).mp h)
      have := e.1
      rw [D]; cases ds : D s <;> cases dx : D x <;> simp_all [join]
    · rw [onApp]
      exact fun q => q.elim e.2.2 (fun p => v p.2)

theorem liftTrace (p r : Tree) (g : Trace n (core p r) b) (h : 3 ≤ ar b) :
    Trace (2+n) (seed p r) (app b (residue p r)) :=
  (boot p r).comp (extend g h (by simp [residue]) (noMark p r)).2

theorem liftGoal (g : Goal (core p r) w) : Goal (seed p r) w := by
  obtain ⟨n,l,k,t⟩ := g
  refine ⟨2+n,l++[residue p r],appendNotes k p r,?_⟩
  rw [← List.cons_append,chainAppend]
  exact liftTrace p r t (high (suffixOn (by decide : 3 ≤ ar J) l))
#print axioms silent
#print axioms boot
#print axioms liftGoal
end BinaryShell
