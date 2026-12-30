import F50ReceiptRoot
import F50Ambiguity

/- One and the same terminal carrier has the true readable account and
   exponentially many abstract output witnesses. No choice of a second
   physical trajectory is involved. -/
namespace Fixed50.ReceiptLimit
open Bare Relay
open LinearBridge (literal)
open Fixed50.Result (tree)
open Fixed50.Loose (table pre done Raises)
open Fixed50.Receipt (First extract account original)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def last (w : Word) : Rows.State := ⟨.stop,[true,true,true],[],[],[],[true],w⟩

theorem simultaneous (x : Word) :
    ∃ k t, First (tree table x) k t ∧ original t = some (table,Standard.input x) ∧
      (account t).ids = pre ++ Loose.exit (literal x) ∧
      (account t).out = literal x ∧ Observable.Event (tree table x) x k ∧
      ∀ w, Raises x w → Trial.Memory (done (literal w)) (extract t) := by
  let u := literal x
  have g : Price.Journey (start table (Standard.input x))
      (pre ++ Loose.exit u) (.run (last u)) := Loose.actual u (Ambiguity.nonempty x)
  obtain ⟨k,t,a,r,b,stack,_⟩ := Receipt.contents g rfl
  have f : First (tree table x) k t := a
  have v : (account t).out = literal x := congrArg Strip.Account.out b.1
  have ev := ((ReceiptRoot.verified Ambiguity.program).2 x k t f).2
  rw [v,show Standard.out (literal x)=x from Standard.recoverWord x] at ev
  obtain ⟨_,_,_,_,_,_,old,_,_,_,_⟩ :=
    ExactMemory.realized (Loose.arrive u (Ambiguity.nonempty x))
  refine ⟨k,t,f,r,congrArg Strip.Account.ids b.1,v,ev,?_⟩
  intro w h
  have raised := Loose.inflate (Ambiguity.liftCells h) old
  unfold Logbook.archive at stack
  rw [ExactMemory.concat] at stack
  exact ⟨_,raised,stack⟩

theorem all (n : Nat) :
    let x := List.replicate n false
    ∃ k t, First (tree table x) k t ∧
      Standard.out (Strip.read (extract t)).out = x ∧
      Observable.Event (tree table x) x k ∧
      ∀ w : Word, w.length = n → Trial.Memory (done (literal w)) (extract t) := by
  let x := List.replicate n false
  obtain ⟨k,t,f,_,_,v,ev,h⟩ := simultaneous x
  have e : (Strip.read (extract t)).out = literal x := v
  refine ⟨k,t,f,by rw [e];exact Standard.recoverWord _,ev,?_⟩
  intro w len
  apply h
  change Raises (List.replicate n false) w
  rw [← len]
  exact Loose.bottom w

end

#print axioms Fixed50.ReceiptLimit.simultaneous
#print axioms Fixed50.ReceiptLimit.all
end Fixed50.ReceiptLimit
