import RelayTagged

/- An autonomous head run is unaffected by surrounding arguments. The
   labels of the exposed occurrence survive extension by every suffix. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Term
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b : Term} {l : List Term} {x : Tree} {i : Nat}

theorem extend (e : contract l=some b) (s : List Term) :
    contract (l++s)=some (push b s) := by
  cases l with
  | nil => contradiction
  | cons f l =>
    cases l with
    | nil => contradiction
    | cons g l =>
      cases l with
      | nil => contradiction
      | cons x l =>
        cases e
        rw [append];rfl

theorem suffix (e : step a=some b) (s : List Term) :
    step (push a s)=some (push b s) := by
  rw [step,fields]
  exact extend e s

theorem liftStep (e : step (old x)=some b) (s : List Tree) :
    step (old (chain x s))=some (push b (s.map old)) := by
  have g : args (chain x s) []=args x []++s := by
    rw [Forest.col]
    exact BinaryShell.argCat x [] s
  rw [step,stack,g,List.map_append]
  exact extend e _

theorem extra (h : 0<i) (e : run x i=some a) (s : List Tree) :
    run (chain x s) i=some (push a (s.map old)) := by
  induction i generalizing a with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => exact liftStep e s
    | succ i =>
      rw [run] at e
      cases g : run x (i+1) with
      | none => rw [g] at e;contradiction
      | some b =>
        rw [g,Option.bind_some] at e
        rw [run,ih (by omega) g,Option.bind_some]
        exact suffix e _

def Restart (r : Tree) :=
  ∃ k t, 0<k ∧ k≤19 ∧ run r k=some t ∧ Intact.Proper r (anchor t) ∧ Fibre.Live (anchor t)

theorem enlarge (e : Restart x) (s : List Tree) : Restart (chain x s) := by
  obtain ⟨k,t,p,q,f,g,v⟩ := e
  exact ⟨_,_,p,q,extra p f s,by rw [keep];exact g.more s,by rw [keep];exact v⟩

theorem forget (e : Restart x) : Intact.Reset x := by
  obtain ⟨k,t,p,q,f,g,v⟩ := e
  exact ⟨k,anchor t,(outside t).map erase,p,q,by rw [runOK f,boundary],g,v⟩

#print axioms Relay.Tagged.extend
#print axioms Relay.Tagged.suffix
#print axioms Relay.Tagged.extra
#print axioms Relay.Tagged.enlarge
#print axioms Relay.Tagged.forget
end Relay.Tagged
