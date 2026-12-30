import F50ReceiptRoot

/- The stream is read in the term at validation. Each bit corresponds
   to one tried row. It is not the stream of growth parities. -/
namespace Fixed50.Decisions
open Bare Relay Physical
open Fixed50.Receipt (First account extract)
open Fixed50.Votes (pos packet)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def stream (t : Tree) := Votes.bits (extract t)
def raw (t : Tree) := (Votes.run (stream t)).out

def Accurate (t : Tree) : Prop :=
  stream t = (account t).ids.flatMap packet ++ List.replicate 50 false ∧
  Votes.run (stream t) = ⟨[],(account t).ids,(account t).out⟩

variable {p z : Word} {n i : Nat} {t : Tree}

theorem actual (h : First (seed (channel p z)) i t) (v : ReceiptRoot.Replay p z t) :
    Accurate t := by
  obtain ⟨_,js,a,_,stop,g,b,c⟩ := v
  have j := ExactMemory.join (Price.quiet (loading p z).1) g
  obtain ⟨_,u,f,_,seen,_⟩ := Receipt.contents j stop
  have k := (Receipt.unique h f).2
  unfold Accurate
  rw [b,c,k]
  exact ⟨seen.2.1.trans (Votes.endWord _),seen.2.2⟩

theorem lengths (js : List Nat) :
    (js.flatMap packet).length = js.length + (js.map pos).sum := by
  induction js with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,List.map_cons,List.sum_cons]
    rw [packet,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega

theorem count (h : Accurate t) :
    (stream t).length = (account t).ids.length + ((account t).ids.map pos).sum + 50 := by
  rw [h.1,List.length_append,lengths,List.length_replicate]

theorem reading (h : Accurate t) : raw t = (account t).out :=
  congrArg Votes.Scan.out h.2

theorem graph (q : Fin n) (M : ROM.Machine n) (z w : Word) :
    LogProof.Result (M false) (Contract.input q z) w ↔
      ∃ i t, First (atInput q M z) i t ∧ raw t=w := by
  rw [ReceiptRoot.raw q M z w]
  constructor
  · rintro ⟨k,u,f,g⟩
    have e := actual (p:=file q M) (z:=z) f (ReceiptRoot.faithful f).1
    exact ⟨k,u,f,(reading e).trans g⟩
  · rintro ⟨k,u,f,g⟩
    have e := actual (p:=file q M) (z:=z) f (ReceiptRoot.faithful f).1
    exact ⟨k,u,f,(reading e).symm.trans g⟩

def Computes (p : Word) (f : Word →. Word) : Prop :=
  (∀ x y, y ∈ f x ↔ ∃ i t, First (tree p x) i t ∧ Standard.out (raw t)=y) ∧
  ∀ x i t, First (tree p x) i t → Accurate t ∧
    Observable.Event (tree p x) (Standard.out (raw t)) i

theorem lift {f : Word →. Word} (r : ReceiptRoot.Recovered p f) : Computes p f := by
  have atSignal (x : Word) (k : Nat) (u : Tree) (h : First (tree p x) k u) : Accurate u :=
    actual (p:=p) (z:=Standard.input x) h (r.2 x k u h).1
  constructor
  · intro x y
    rw [r.1 x y]
    constructor
    · rintro ⟨k,u,h,g⟩
      exact ⟨k,u,h,by rw [reading (atSignal x k u h),g]⟩
    · rintro ⟨k,u,h,g⟩
      rw [reading (atSignal x k u h)] at g
      exact ⟨k,u,h,g⟩
  · intro x k u h
    have a := atSignal x k u h
    rw [reading a]
    exact ⟨a,(r.2 x k u h).2⟩

theorem fixed (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      WordRoot.Program q T f ∧ Computes (file q (Blocks.twin T)) f := by
  constructor
  · intro h
    obtain ⟨n,T,q,u,r⟩ := (ReceiptRoot.fixed f).mp h
    exact ⟨n,T,q,u,lift r⟩
  · rintro ⟨n,T,q,u,_⟩
    exact (WordRoot.direct f).mpr ⟨n,T,q,u⟩

end

#print axioms Fixed50.Decisions.actual
#print axioms Fixed50.Decisions.lengths
#print axioms Fixed50.Decisions.count
#print axioms Fixed50.Decisions.reading
#print axioms Fixed50.Decisions.graph
#print axioms Fixed50.Decisions.lift
#print axioms Fixed50.Decisions.fixed
end Fixed50.Decisions
