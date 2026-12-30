import F50Surcharge
import F50Replacement
import F50ExactMemory

/- Pay the 50 disabled lines after the last logical success. The stopping
   round starts with a scan and a fork, hence at least two successes occur
   after the preamble. Only valid ROM images are used to infer this. -/
namespace Fixed50.EndCost
open Bare Bare.Tree Relay Physical
open Fixed50.Price (amount Journey depth gain)
open Fixed50.TurnCost (waste overhead)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def bill (h : Nat) (js : List Nat) := amount h js + overhead js
def signal (a : Tree) (i : Nat) :=
  ∃ x, (orbit a i=some x ∨ LeftmostH.iter a i=some x) ∧ Beacon.On x
variable {s u : Config} {js : List Nat} {n i : Nat} {p z : Word}

theorem close {a : Rows.State} (j : Journey (start p z) js (.run a)) (d : a.pc = .stop)
    (sig : signal (seed (channel p z)) i) :
    13 + bill (depth (channel p z)) js + waste rows ≤ i := by
  obtain ⟨x,e,on⟩ := sig
  obtain ⟨_,boot,t⟩ := Protocol.startAt p z
  obtain ⟨m,y,r,b,run,u⟩ := TurnCost.duration j t
  rw [Price.initialMass] at b
  obtain ⟨k,v,f,finish,_,l,_,endPath⟩ := TurnCost.terminal u d
  have tr := (boot.comp run).comp (finish.comp endPath)
  have ar := Beacon.high (Beacon.suffixOn (a:=OutputGuard.J) (by decide) l)
  have g := BinaryShell.liftTrace controller (Safety.body (channel p z)) tr ar
  have lifted := Boot.liftTrace g (Nat.le_trans ar (Nat.le_succ _))
  have before := e.elim (Beacon.pull _ _ on).mp id
  have le : _ ≤ i := Nat.le_of_not_gt (fun t => lifted.before t before on)
  unfold bill
  omega

theorem path {a b : Rows.State} (g : Rows.Path a b) :
    ∃ ds, Journey (.run a) ds (.run b) := by
  induction g with
  | nil => exact ⟨[],.nil _⟩
  | cons j h _ ih =>
    obtain ⟨ds,k⟩ := ih
    exact ⟨j::ds,.cons (by rw [continuation,h];rfl) k⟩

theorem round {a b} (g : Cycle.Turn false a b) :
    ∃ js : List Nat, 2 ≤ js.length ∧ Journey (.run (Rows.embed a)) js (.run (Rows.embed b)) := by
  obtain ⟨i,u,v,f,k,d⟩ := Rows.turn g
  obtain ⟨ds,m⟩ := path d
  refine ⟨i::8::ds,by simp,.cons (u:=.run u) ?_ (.cons ?_ m)⟩
  · rw [continuation,f];rfl
  · rw [continuation,k];rfl

theorem report {a w} (g : Cycle.Report a w) :
    ∃ (js : List Nat) (b : Rows.State), 2 ≤ js.length ∧ b.pc = Rows.Pc.stop ∧ b.out=w ∧
      Journey (.run (Rows.embed a)) js (.run b) := by
  induction g with
  | @halt a b t d =>
    obtain ⟨js,k,p⟩ := round t
    exact ⟨js,Rows.embed b,k,by change Rows.label b.p = _;rw [d];rfl,rfl,p⟩
  | cont t _ _ ih =>
    obtain ⟨js,k,p⟩ := round t
    obtain ⟨ds,b,_,g,h,u⟩ := ih
    exact ⟨js++ds,b,by rw [List.length_append];omega,g,h,ExactMemory.join p u⟩

theorem paid (q : Fin n) (M : ROM.Machine n)
    (sig : signal (atInput q M z) i) :
    let p := file q M
    ∃ (js : List Nat) (a : Rows.State), 2 ≤ js.length ∧ a.pc = Rows.Pc.stop ∧
      Journey (scan p z) js (.run a) ∧
      13 + bill (depth (channel p z)) (preamble p ++ js) + waste rows ≤ i := by
  have r : BinaryLift.Source (atInput q M z) (LogProof.Result (M false) (Contract.input q z)) :=
    Boot.source (Replacement.source q M (Replacement.actual (file q M) z))
  have ok : ∃ w, LogProof.Result (M false) (Contract.input q z) w := by
    by_contra f
    obtain ⟨_,_,gt,tr,_⟩ := r.divergence f i
    obtain ⟨x,h,g⟩ := sig
    exact tr.before gt (h.elim (Beacon.pull _ _ g).mp id) g
  obtain ⟨w,f⟩ := ok
  obtain ⟨js,b,k,d,_,t⟩ := report ((Cycle.graph q M [] z w).mp f)
  have tail : Journey (scan (file q M) z) js (.run b) := t
  have u := ExactMemory.join (Price.quiet (loading (file q M) z).1) tail
  exact ⟨js,b,k,d,tail,close u d sig⟩

#print axioms Fixed50.EndCost.close
#print axioms Fixed50.EndCost.path
#print axioms Fixed50.EndCost.round
#print axioms Fixed50.EndCost.report
#print axioms Fixed50.EndCost.paid
end Fixed50.EndCost
