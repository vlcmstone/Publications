import F50Receipt
import F50EndCost
import F50WordRoot

/- The same signal that closes the parity stream also permits reading
   the complete successful tag sequence from the retained carrier. -/
namespace Fixed50.ReceiptRoot
open Bare Relay Physical
open Fixed50.Receipt (First original account)
open Fixed50.Result (tree)
open Fixed50.Price (Journey)
open LinearBridge (literal)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Replay (p z : Word) (t : Tree) : Prop :=
  original t = some (p,z) ∧
  ∃ (js : List Nat) (a : Rows.State), 2 ≤ js.length ∧ a.pc = .stop ∧
    Journey (scan p z) js (.run a) ∧ (account t).ids = preamble p ++ js ∧
    (account t).out = a.out

variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z w x y : Word} {t u : Tree} {i j : Nat}

theorem realizes (h : LogProof.Result (M false) (Contract.input q z) w) :
    ∃ k t, First (atInput q M z) k t ∧ Replay (file q M) z t ∧ (account t).out = w := by
  obtain ⟨ds,a,s,st,e,g⟩ := EndCost.report ((Cycle.graph q M [] z w).mp h)
  let p := file q M
  have v : Journey (scan p z) ds (.run a) := g
  have run := ExactMemory.join (Price.quiet (loading p z).1) v
  obtain ⟨k,t,f,r,b,_⟩ := Receipt.contents run st
  have o : (account t).out = a.out := congrArg Strip.Account.out b.1
  exact ⟨k,t,f,⟨r,ds,a,s,st,v,congrArg Strip.Account.ids b.1,o⟩,o.trans e⟩

theorem faithful (f : First (atInput q M z) i t) :
    Replay (file q M) z t ∧ LogProof.Result (M false) (Contract.input q z) (account t).out := by
  have r : BinaryLift.Source (atInput q M z) (LogProof.Result (M false) (Contract.input q z)) :=
    Boot.source (Replacement.source q M (Replacement.actual (file q M) z))
  have g : ∃ w, LogProof.Result (M false) (Contract.input q z) w := by
    by_contra no
    obtain ⟨_,_,gt,tr,_⟩ := r.divergence no i
    exact tr.before gt f.1.2.2 f.2
  obtain ⟨w,h⟩ := g
  obtain ⟨k,u,v,b,e⟩ := realizes (M:=M) h
  have a := (Receipt.unique f v).2
  rw [a,e]
  exact ⟨b,h⟩

theorem raw (q : Fin n) (M : ROM.Machine n) (z w : Word) :
    LogProof.Result (M false) (Contract.input q z) w ↔
      ∃ i t, First (atInput q M z) i t ∧ (account t).out=w := by
  constructor
  · intro h
    obtain ⟨k,t,f,_,e⟩ := realizes (M:=M) h
    exact ⟨k,t,f,e⟩
  · rintro ⟨k,t,f,rfl⟩
    exact (faithful f).2

theorem synchronous (a : Main.PhysicalLaw u) (f : First u i t)
    (e : Observable.Event u y j) : i=j := by
  have live := (Observable.readAt _ _).mp (e.2.1 j (Nat.le_refl _)).1
  have le := Receipt.earliest f (.inl (Observable.trajectory a j).1) live.1
  refine Nat.le_antisymm le (Nat.le_of_not_gt ?_)
  intro lt
  have no := (Observable.absent _).mp (e.1 i lt).1
  rw [Observable.atTime f.1.2.1] at no
  exact no f.2

def Recovered (p : Word) (f : Word →. Word) : Prop :=
  (∀ x y, y ∈ f x ↔ ∃ i t, First (tree p x) i t ∧ Standard.out (account t).out=y) ∧
  ∀ x i t, First (tree p x) i t →
    Replay p (Standard.input x) t ∧
    Observable.Event (tree p x) (Standard.out (account t).out) i

theorem verified {T : Tape.TM n} {f : Word →. Word} (h : WordRoot.Program q T f) :
    Recovered (file q (Blocks.twin T)) f := by
  let M := Blocks.twin T
  have value (x : Word) (k : Nat) (t : Tree) (b : First (atInput q M (Standard.input x)) k t) :
      Standard.out (account t).out ∈ f x := by
    obtain ⟨y,g,e⟩ := (h.source x _).mp (faithful b).2
    rw [e,show Standard.out (literal y)=y from Standard.recoverWord y]
    exact g
  constructor
  · intro x y
    constructor
    · intro g
      have c := (h.source x (literal y)).mpr ⟨y,g,rfl⟩
      obtain ⟨j,u,e,_,k⟩ := realizes (M:=M) c
      exact ⟨j,u,e,by rw [k];exact Standard.recoverWord _⟩
    · rintro ⟨j,u,e,rfl⟩
      exact value x j u e
  · intro x i t e
    have d := h.decoded x
    obtain ⟨j,ev,_⟩ := d.success _ (value x i t e)
    have u := synchronous d.active e ev
    have b : First (atInput q M (Standard.input x)) i t := e
    exact ⟨(faithful b).1,u.symm ▸ ev⟩

theorem fixed (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      WordRoot.Program q T f ∧ Recovered (file q (Blocks.twin T)) f := by
  constructor
  · intro h
    obtain ⟨n,T,q,u⟩ := WordRoot.compile h
    exact ⟨n,T,q,u,verified u⟩
  · rintro ⟨n,T,q,u,_⟩
    exact (WordRoot.direct f).mpr ⟨n,T,q,u⟩

end

#print axioms Fixed50.ReceiptRoot.realizes
#print axioms Fixed50.ReceiptRoot.faithful
#print axioms Fixed50.ReceiptRoot.raw
#print axioms Fixed50.ReceiptRoot.synchronous
#print axioms Fixed50.ReceiptRoot.verified
#print axioms Fixed50.ReceiptRoot.fixed
end Fixed50.ReceiptRoot
