import RelayCacheFinite
import RelayQuestionTable

/- Read the cached pair exactly when the first observation is open.
   In every other case the original direct body is used. -/
namespace Relay.Cache
open Bare Bare.Tree
open Question (DFA Cube pair nothing compiled)
open Tagged (Find)
open Early (Opened Clear Seek Patch)
open Look (scan arms)
open Radius (inspect)
set_option maxHeartbeats 1750000
set_option maxRecDepth 8192
variable {n m : Nat} {x y a b : Tree} {Q : DFA n m}

def result (Q : DFA n m) (x : Tree) := kids (run Q 19 x)

theorem no (Q : DFA n m) (s : Seek x y) (e : arms (scan y).2=none) :
    result Q x=nothing n m ∧ supply Q 19 x=compiled Q x (result Q x) := by
  have g : (run Q 19 x).cur.offer=none := (consistent Q).fail s e
  have j := Early.idle s e
  constructor
  · rw [result,kids,g]
    simp [directOK,DirectRead.under,DirectRead.base,DirectRead.atCut,j]
  · rw [supply,answer,g,result,kids,g]
    rw [directOK]
    rfl

theorem signalIrrelevant (Q : DFA n m) (s : List Nat) (k : Cube n m) (b : Bool) :
    Question.answer Q s true false k=Question.answer Q s true b k := by
  funext p q d
  simp [Question.answer]

theorem yes (Q : DFA n m) (f : Find x y) (e : arms (scan y).2=some (a,b)) :
    result Q x=pair Q (supply Q 19 a) (supply Q 19 b) ∧
    supply Q 19 x=compiled Q y (result Q x) := by
  have g : (run Q 19 x).cur.offer=some (Question.code n y,pair Q (supply Q 19 a) (supply Q 19 b)) := by
    change (record Q 19 x).offer=_
    rw [(consistent Q).complete f,report,DirectRead.atCut,e]
    rfl
  have j : (scan y).2.isSome=true := by
    cases t : (scan y).2 with
    | none => rw [t] at e;contradiction
    | some => rfl
  constructor
  · rw [result,kids,g]
  · rw [supply,answer,g,compiled,j,result,kids,g]
    exact signalIrrelevant _ _ _ _

#print axioms Relay.Cache.no
#print axioms Relay.Cache.signalIrrelevant
#print axioms Relay.Cache.yes
end Relay.Cache
