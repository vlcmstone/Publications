import F50Observable

/- Statements before the interpretation of tape symbols as literal cells.
   The same instant and the same raw word for both observations, for
   every source table, including non-twins and non-literal results. -/
namespace Fixed50.RawTime
open Bare Relay Free Physical
open Fixed50.Observable (state bits trajectory atTime read readAt)
open Relay.JointGraph (Both)
open Relay.Numeric (sync observe)
open Beacon (On)
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def raw (a : Tree) (i : Nat) :=
  Pace.pay (Capacity.scan Capacity.sizes.1 ⟨1,by decide⟩ (bits a i))
structure At (a : Tree) (w : Word) (j : Nat) : Prop where
  active : Main.PhysicalLaw a
  before : ∀ i, i<j → ¬ On (state a i) ∧ 3 ∉ raw a i
  after : ∀ i, j≤i → On (state a i) ∧ Interfaces.stream (state a i)=w ∧
                    raw a i=w.map digit ++ [3]
  once : ∀ i, BareEvent.flat (state a i) ↔ i=j
  keep : ∀ t, Path (state a j) t → On t ∧ Interfaces.stream t=w

variable {a : Tree} {w : Word} {j : Nat} {R : Word → Prop}

theorem actual (p : Main.PhysicalLaw a) (i : Nat) :
    raw a i = Pace.pay (observe a i) := by
  rw [raw,← Observable.parities p,Capacity.fixed]; rfl

theorem signal (b : Both a R) (s : sync a R) (h : R w) : ∃ j, At a w j := by
  have p := Main.physical b
  obtain ⟨j,t,g,hf,z⟩ := s.2.2.1 w h
  obtain ⟨k,u,_,_,_,on,word,early,only⟩ := (BinaryLift.first b.1 w).2.2.mp h
  obtain ⟨e,d⟩ := only j t (.inl g) hf
  subst k u
  have stays {v : Tree} (r : Path t v) : On v ∧ Interfaces.stream v=w := by
    obtain ⟨v₁,v₂,_⟩ := (b.2 w).2.2.2.1 t v (Free.path g) on r
    exact ⟨v₁,v₂.trans word⟩
  refine ⟨j,p,?_,?_,?_,?_⟩
  · intro i l
    refine ⟨early i l _ (.inl (trajectory p i).1),?_⟩
    rw [actual p]
    exact fun m => z.1 i l (List.mem_filter.mp m).1
  · intro i l
    have r : Path t (state a i) := by
      rcases Nat.eq_or_lt_of_le l with d|d
      · subst i; rw [atTime g]; exact .nil _
      · obtain ⟨_,q,o⟩ := Once.later g d (trajectory p i).1
        exact .more (headStep q) o
    exact ⟨(stays r).1,(stays r).2,(actual p i).trans (z.2 i l)⟩
  · intro i
    constructor
    · exact fun f => (only i _ (.inl (trajectory p i).1) f).1.symm
    · intro v
      subst i
      rw [atTime g]
      exact hf
  · intro v r
    rw [atTime g] at r
    exact stays r

theorem source {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) :
    LogProof.Result (M false) (Contract.input q z) w ↔ ∃ j, At (atInput q M z) w j := by
  let R := LogProof.Result (M false) (Contract.input q z)
  have b : Both (atInput q M z) R := Result.tape q M z (fun _ => Iff.rfl)
  have s : sync (atInput q M z) R := Coverage.onColumn Result.verified M q z (fun _ => Iff.rfl)
  constructor
  · exact signal b s
  · rintro ⟨k,h⟩
    obtain ⟨u,v,_⟩ := h.after k (Nat.le_refl _)
    exact (b.2 w).2.2.1.mpr ⟨_,Free.path (trajectory h.active k).1,u,v⟩

theorem exclusive (h : At a w j) {v : Word} {i : Nat} (k : At a v i) :
    j=i ∧ w=v := by
  have e := (k.once j).mp ((h.once j).mpr rfl)
  subst i
  exact ⟨rfl,((h.after _ (Nat.le_refl _)).2.1).symm.trans (k.after _ (Nat.le_refl _)).2.1⟩

theorem decoders (h : At a w j) (i : Nat) (e : j≤i) :
    read (state a i)=some (Standard.out w) ∧
    Observable.run Observable.initial (bits a i) = Stream.strip 0 (w.map digit ++ [3]) := by
  obtain ⟨o,v,d⟩ := h.after i e
  refine ⟨(readAt _ _).mpr ⟨o,congrArg Standard.out v⟩,?_⟩
  rw [Observable.online]
  exact congrArg (Stream.strip 0) d

end

#print axioms Fixed50.RawTime.actual
#print axioms Fixed50.RawTime.signal
#print axioms Fixed50.RawTime.source
#print axioms Fixed50.RawTime.exclusive
#print axioms Fixed50.RawTime.decoders
end Fixed50.RawTime
