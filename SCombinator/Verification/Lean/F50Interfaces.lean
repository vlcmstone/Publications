import F50Printer
import F50Fused
import F50Isolation
import F50Candidate

/- The two input phases distinguish the file alphabet from occurrences of
   the same two letters in the data. Paired input is not a promise that
   the file is a valid program. Input recovery is independent of success. -/
namespace Fixed50.Weak
open Bare Relay Free Physical
open Fixed50.Result (tree)
open Fixed50.Printer (Letter request printTape)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def recover (t : Tree) : Option (Word × Word) :=
  (Recall.readRaw t).map fun d => (d.1, Standard.out (LogProof.readTape d.2))

theorem every {t : Tree} {p x : Word} (h : Path (tree p x) t) :
    recover t = some (p,x) := by
  change Path (seed (channel p (Standard.input x))) t at h
  rw [recover,Isolation.recall h]
  change some (p,Standard.out (LogProof.readTape (Input.raw (LinearBridge.literal x)))) = _
  rw [Input.readRaw,Standard.recoverWord]

theorem disjoint {t : Tree} {p q x y : Word} (l : Path (tree p x) t)
    (r : Path (tree q y) t) : p=q ∧ x=y :=
  Prod.mk.inj (Option.some.inj ((every l).symm.trans (every r)))

def Printed (p x : Word) : Prop :=
  printTape (request p x)=Candidate.inputCode p x ∧
  Syntax.parse Tree.S Tree.app (printTape (request p x))=tree p x ∧
  (printTape (request p x)).length=1349373+1296*p.length+16848*x.length

theorem exactInput (p x : Word) : Printed p x := by
  have e : printTape (request p x) = Syntax.code (tree p x) := Printer.exactCode p x
  unfold Printed
  rw [e,Syntax.recover,Input.lengthCode,(Observable.physicalSize p x).1]
  exact ⟨rfl,rfl,by omega⟩

theorem two (b : Bool) :
    (printTape (request [b] [])).length+15552=(printTape (request [] [b])).length := by
  rw [(exactInput [b] []).2.2,(exactInput [] [b]).2.2]; rfl

/-- A one-state sequential printer, even with an arbitrary initial and
    final word, assigns the same length to equal multisets of letters. -/
theorem oneStateImpossible (a z : Word) (e : Letter → Word) :
    ¬ ∀ p x, a ++ (request p x).flatMap e ++ z=Candidate.inputCode p x := by
  intro h
  have v := two false
  rw [(exactInput [false] []).1,(exactInput [] [false]).1,← h,← h] at v
  change (a ++ (e (some false) ++ (e none ++ [])) ++ z).length+15552 =
    (a ++ (e none ++ (e (some false) ++ [])) ++ z).length at v
  simp only [List.length_append,List.length_nil] at v
  omega

structure Bounds : Prop where
  printer : ∀ p x : Word, Printed p x
  written : ∀ q w, (Printer.printFrom q w).length ≤ 34344*w.length
  strict : ∀ (a z : Word) (e : Letter → Word), ¬ ∀ p x, a ++ (request p x).flatMap e ++ z=Candidate.inputCode p x
  «recall» : ∀ {p x : Word} {t : Tree}, Path (tree p x) t → recover t=some (p,x)
  view : ∀ t, CellReader.read t=Observable.read t ∧
             22*CellReader.tariff t+375 ≤ 419*SizeH.nodes t
  output : ∀ q b, (CellReader.fire q b).2.length ≤ 1
  increment : ∀ q b, (Observable.emit q b).length ≤ 1
  domain : ∀ q : Observable.State, (q.1.val-1)*39+q.2.val < 4134

theorem limits : Bounds :=
  ⟨exactInput,Printer.limit,oneStateImpossible,fun {_ _ _} h => every h,
   fun t => ⟨CellReader.allTrees t,(CellReader.costs t).2.2.2.2⟩,
   CellReader.tiny,fun q b => (Observable.single q b).1,Observable.bound⟩

end

#print axioms Fixed50.Weak.every
#print axioms Fixed50.Weak.disjoint
#print axioms Fixed50.Weak.exactInput
#print axioms Fixed50.Weak.two
#print axioms Fixed50.Weak.oneStateImpossible
#print axioms Fixed50.Weak.limits
end Fixed50.Weak
