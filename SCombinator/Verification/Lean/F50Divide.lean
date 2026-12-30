import F50Gate
import F50Result
import RelayBranching

/- Two independent writer calls at the actual gate. Both start with
   an empty external log. The old suffix is retained once outside. -/
namespace Fixed50.Divide
open Bare Bare.Tree Relay Physical Free
open Fixed50.Backwards (fork forkIn)
open Fixed50.Boundaries (History)
open Relay.Engine (Y ret move28 move31)
open Relay.Bifurcate (choice)
open Relay.Service (child duo)
open Relay.Stacks
open Relay.Ledger (response rhs)
open Relay.Drive (Big)
open Relay.Clean (Good)
open Simulation (At Laws)
open Contract (chain)
open Growth (LargePath)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {a rest : List Line} {x y z u : Tree} {s b : Rows.State} {r : List Tree}
theorem left (h : Good (app x y)) : Good x := ⟨h.1.1,h.2.1⟩
theorem right (h : Good (app x y)) : Good y := ⟨h.1.2.1,h.2.2.1⟩
theorem under (l : List Tree) (h : Good (chain x l)) : Good x := by
  induction l generalizing x with
  | nil => exact h
  | cons a r ih => exact left (ih (x:=app x a) h)
theorem path {m} (e : Beacon.Trace m x y) : Path x y := by
  induction e with
  | nil => exact .nil _
  | step _ g _ ih => exact .more (LeftmostH.sound g) ih

def call (rest : List Line) (z x : Tree) :=
  ret (Y (program rest) z) (response controller x true)
def issue (i : Bool) := Action.old (choice i)
theorem member (i : Bool) : issue i ∈ fork.edges := by
  cases i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
theorem atChild (s : Rows.State) (i : Bool) :
    update fork (issue i) (.run s) = .run (child s i) := by cases i <;> rfl

variable (law : Laws)
include law
theorem runArm (hist : History (.run s) r)
    (old : Stack .right (Orientation.bottom controller) r z)
    (onRow : enabled fork (.run s)=true) (out : s.out=[]) (g : Big x) (i : Bool)
    (clean : Good (Gate.arm i (call rest z x))) :
    ∃ n y, 0<n ∧ Beacon.Trace n (Gate.arm i (call rest z x)) y ∧
      At rows (.run (child s i)) y := by
  have p := Safety.prog rows
  have q := Safety.prog rest
  have h := bySnap q old.size
  have f := bret h (rhs g p true)
  have w := law.writes fork forkIn (issue i) (member i)
  have c := Machine.frame w r
  obtain ⟨y,stack,k,m⟩ := Machine.physical p c (.nil f (.refl _ _))
    (old.shift f (Route.returned old.size q g p true))
  have reset := move28 g h stack.size p
  have log : Beacon.Notes [] (child s i).out := by
    unfold child
    rw [Alternate.results]
    change Beacon.Notes [] s.out
    rw [out]; exact .nil
  obtain ⟨l,o,tr⟩ := (m.thenDo reset).applyTo log
  have run : LargePath 2 (k+16) (Gate.arm i (call rest z x)) (Safety.cursor rows y l) := tr
  obtain ⟨e,good⟩ := Clean.trace clean run
  have legal : allowed (issue i) (.run s)=true := Alternate.legal s i
  have hist' := History.write hist forkIn onRow (member i) legal
  rw [atChild] at hist'
  exact ⟨_,_,by omega,e,y,l,⟨_,hist',stack⟩,o,good,rfl⟩

def Children (s : Rows.State) (x : Tree) :=
  ∃ (br : Bool → Tree) (l : List Tree), Path x (duo (br false) (br true) l) ∧
    ∀ i, ∃ n y, 0<n ∧ Beacon.Trace n (br i) y ∧ At rows (.run (child s i)) y

theorem openHere (d : rows = a++fork::rest) (onRow : enabled fork (.run s)=true)
    (out : s.out=[]) (entry : At (fork::rest) (.run s) u) : Children s u := by
  obtain ⟨z,l,⟨r,h,old⟩,log,clean,rfl⟩ := entry
  have b := old.size
  have p := Safety.prog rows
  have q := Safety.prog rest
  have v := Safety.broad fork
  have f := bySnap q b
  have j := move31 b q v (Safety.query fork (address rest))
  obtain ⟨x,g,k⟩ := Trial.read law.reads d h old (bk v f) (Route.saved b q v)
  rw [onRow] at k
  obtain ⟨m,c⟩ := k.trans (Route.dispatch true v g f p)
  obtain ⟨l',_,t⟩ := (j.thenDo c).applyTo log
  let k₀ := call rest z x
  let tail := Boot.tail 8 k₀ :: l'
  let br (i : Bool) := Gate.arm i k₀
  have big : Big k₀ := bret f (rhs g p true)
  have pay : LargePath 2 1 (chain (app (stamp fork (pen fork)) k₀) l')
      (chain (app (pen fork) k₀) tail) := Detach.pay (pen fork) (Boot.marker 8) big l'
  have openGate : LargePath 2 1 (chain (app (pen fork) k₀) tail)
      (duo (br false) (br true) tail) := Detach.pay (Gate.penOf false) (Gate.penOf true) big tail
  obtain ⟨start,endGood⟩ := Clean.trace clean (Drive.comp t (Drive.comp pay openGate))
  have both : Good (app (br false) (br true)) := under tail endGood
  refine ⟨br,tail,path start,?_⟩
  intro i
  have e : Good (br i) := by cases i;exact left both;exact right both
  exact runArm law (rest:=rest) h old onRow out g i e

theorem branch (entry : At rows (.run s) x) (q : Rows.step s=some (8,b))
    (out : s.out=[]) : Children s x := by
  have w : step (.run s) = some (8,.run b) := by rw [continuation,q];rfl
  obtain ⟨a,i,t,_,_,d,f,k,_,_,tag,_⟩ := Fixed50.first w
  have eq := Integrity.unique (by rw [d];simp : i∈rows) forkIn tag.symm
  subst i
  have cut : rows = ([] ++ a) ++ fork::t := d
  have pos : At (a++fork::t) (.run s) x := d ▸ entry
  obtain ⟨_,_,tr,next⟩ := Simulation.bypass law cut f pos
  obtain ⟨br,l,u,k⟩ := openHere law d k out next
  exact ⟨br,l,(path tr).trans u,k⟩

#print axioms Fixed50.Divide.path
#print axioms Fixed50.Divide.atChild
#print axioms Fixed50.Divide.runArm
#print axioms Fixed50.Divide.openHere
#print axioms Fixed50.Divide.branch
end Fixed50.Divide
