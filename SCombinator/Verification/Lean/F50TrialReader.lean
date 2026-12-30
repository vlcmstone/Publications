import F50Decisions

/- Explicit finite control for the internal test outcomes. One transition
   inspects one Boolean. Neither of the two output lists is read. -/
namespace Fixed50.TrialReader
open Bare Relay
open Fixed50.Decisions (Accurate stream)
open Fixed50.Receipt (account)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

abbrev State := Fin 51
def tick (q : State) (b : Bool) : State × Option Line :=
  if h : q.val < rows.length then
    bif b then (0,some rows[q.val]) else
      (⟨q.val+1,by have := inventory.1;omega⟩,none)
  else (q,none)

structure Output where
  control : State
  tags : List Nat
  word : Word

def take (o : Output) (b : Bool) : Output :=
  let (q,v) := tick o.control b
  match v with
  | none => ⟨q,o.tags,o.word⟩
  | some i => ⟨q,o.tags++[i.tag],Ledger.word (Safety.metadata i) true o.word⟩

def expand (o : Output) : Votes.Scan := ⟨rows.drop o.control.val,o.tags,o.word⟩
def read (w : Word) : Output := w.foldl take ⟨0,[],[]⟩

theorem commute (o : Output) (b : Bool) :
    expand (take o b) = Votes.next (expand o) b := by
  obtain ⟨q,js,w⟩ := o
  by_cases h : q.val < rows.length
  · have u : expand ⟨q,js,w⟩ =
        ⟨rows[q.val] :: rows.drop (q.val+1),js,w⟩ := by
      rw [expand,List.drop_eq_getElem_cons h]
    rw [u]
    cases b <;> simp only [take,tick,dite_eq_left h,Bool.cond_true,Bool.cond_false] <;> rfl
  · have u : expand ⟨q,js,w⟩ = ⟨[],js,w⟩ := by
      rw [expand,List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]
    rw [u]
    simp only [take,tick,dite_eq_right h]; exact u

theorem lift (w : Word) (o : Output) :
    expand (w.foldl take o) = w.foldl Votes.next (expand o) := by
  induction w generalizing o with
  | nil => rfl
  | cons b w ih => rw [List.foldl_cons,List.foldl_cons,ih,commute]

theorem implementation (w : Word) : expand (read w) = Votes.run w :=
  lift w ⟨0,[],[]⟩

theorem checked {t : Tree} (h : Accurate t) :
    let a := read (stream t)
    a.control.val=50 ∧ a.tags=(account t).ids ∧ a.word=(account t).out := by
  have v := (implementation (stream t)).trans h.2
  have e : (rows.drop (read (stream t)).control.val).length = 0 :=
    congrArg (fun s : Votes.Scan => s.rest.length) v
  rw [List.length_drop,inventory.1] at e
  have b := (read (stream t)).control.isLt
  exact ⟨by omega,congrArg Votes.Scan.ids v,congrArg Votes.Scan.out v⟩

theorem verified {t : Tree} {i n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word}
    (h : Receipt.First (Physical.atInput q M z) i t) :
    let r := read (stream t)
    r.control.val=50 ∧ r.tags=(account t).ids ∧
      LogProof.Result (M false) (Contract.input q z) r.word := by
  obtain ⟨b,c⟩ := ReceiptRoot.faithful h
  obtain ⟨endAt,ids,w⟩ := checked (Decisions.actual (p:=file q M) (z:=z) h b)
  exact ⟨endAt,ids,w.symm ▸ c⟩

noncomputable section
open Fixed50.Result (tree)
open Fixed50.Receipt (First original)
def sourcePair (t : Tree) : Option (Word × Word) :=
  (original t).map fun v => (v.1,Standard.out (LogProof.readTape v.2))

theorem input {p x : Word} {t : Tree} (h : original t = some (p,Standard.input x)) :
    sourcePair t = some (p,x) := by
  rw [sourcePair,h]
  change some (p,Standard.out (LogProof.readTape (Input.raw (LinearBridge.literal x)))) = _
  rw [Input.readRaw,Standard.recoverWord]

def output (t : Tree) := Standard.out (read (stream t)).word
theorem value {t : Tree} (h : Accurate t) :
    output t = Standard.out (Decisions.raw t) := by
  rw [output,(checked h).2.2,Decisions.reading h]

def Complete (p : Word) (f : Word →. Word) : Prop :=
  (∀ x y, y ∈ f x ↔ ∃ k t, First (tree p x) k t ∧ output t = y) ∧
  ∀ x k t, First (tree p x) k t →
    sourcePair t = some (p,x) ∧
    (read (stream t)).control.val = 50 ∧ (read (stream t)).tags=(account t).ids ∧
    (stream t).length=(account t).ids.length+((account t).ids.map Votes.pos).sum+50 ∧
    Observable.Event (tree p x) (output t) k

theorem together {p : Word} {f : Word →. Word} (r : ReceiptRoot.Recovered p f) :
    Complete p f := by
  have g := Decisions.lift r
  constructor
  · intro x y
    rw [g.1 x y]
    constructor
    · rintro ⟨k,t,h,e⟩
      exact ⟨k,t,h,(value (g.2 x k t h).1).trans e⟩
    · rintro ⟨k,t,h,e⟩
      exact ⟨k,t,h,(value (g.2 x k t h).1).symm.trans e⟩
  · intro x k t h
    obtain ⟨b,e⟩ := g.2 x k t h
    rw [value b]
    exact ⟨input (r.2 x k t h).1.1,(checked b).1,(checked b).2.1,Decisions.count b,e⟩

theorem fixed (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      WordRoot.Program q T f ∧ Complete (file q (Blocks.twin T)) f := by
  constructor
  · intro h
    obtain ⟨n,T,q,u,r⟩ := (ReceiptRoot.fixed f).mp h
    exact ⟨n,T,q,u,together r⟩
  · rintro ⟨n,T,q,u,_⟩
    exact (WordRoot.direct f).mpr ⟨n,T,q,u⟩

end

#print axioms Fixed50.TrialReader.commute
#print axioms Fixed50.TrialReader.lift
#print axioms Fixed50.TrialReader.implementation
#print axioms Fixed50.TrialReader.checked
#print axioms Fixed50.TrialReader.verified
#print axioms Fixed50.TrialReader.input
#print axioms Fixed50.TrialReader.value
#print axioms Fixed50.TrialReader.together
#print axioms Fixed50.TrialReader.fixed
end Fixed50.TrialReader
