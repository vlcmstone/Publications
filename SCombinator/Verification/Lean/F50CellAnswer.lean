import F50CellStream

/- For every table, the complete-cell adapters agree at every instant.
   In particular the 106 x 48 parity reader also characterizes Partrec,
   without any assumption about the output syntax of an arbitrary table. -/
namespace Fixed50.CellStream
open Bare Relay Free Physical
open Fixed50.Observable (bits state read atTime trajectory)
open Fixed50.Result (tree)
open Relay.JointGraph (Both)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {a : Tree} {w y : Word} {i j : Nat} {R : Word → Prop}

theorem passes (a : Tree) (i : Nat) :
    3 ∈ run initial (bits a i) ↔ 3 ∈ RawTime.raw a i := by
  rw [raw,alarm]

theorem absent (k : 3 ∉ RawTime.raw a i) :
    decode (bits a i)=none := by
  cases h : decode (bits a i) with
  | none => rfl
  | some z =>
    have u := (Character.checked _ _).mp h
    exact (k ((passes _ _).mp (by rw [u,Character.output]; simp))).elim

theorem atSignal (h : RawTime.At a w j) (e : j≤i) :
    read (state a i)=some (Standard.out w) ∧
    run initial (bits a i)=Character.output (Standard.out w) ∧
    decode (bits a i)=some (Standard.out w) := by
  have u : run initial (bits a i)=Character.output (Standard.out w) := by
    rw [raw,(h.after i e).2.2,committed]
  exact ⟨(RawTime.decoders h i e).1,u,(Character.checked _ _).mpr u⟩

theorem simultaneous (b : Both a R) (s : Numeric.sync a R) (i : Nat) :
    read (state a i)=decode (bits a i) := by
  by_cases d : ∃ w, R w
  · obtain ⟨z,k⟩ := d
    obtain ⟨j,h⟩ := RawTime.signal b s k
    rcases Nat.lt_or_ge i j with l|l
    · obtain ⟨u,v⟩ := h.before i l
      exact ((Observable.absent _).mpr u).trans (absent v).symm
    · obtain ⟨u,_,v⟩ := atSignal h l
      exact u.trans v.symm
  · have p := Main.physical b
    have u := ((JointGraph.silent b d).2 _ (Free.path (trajectory p i).1)).1
    have v : 3 ∉ RawTime.raw a i := by
      rw [RawTime.actual p]
      exact fun m => s.2.2.2 d i (List.mem_filter.mp m).1
    exact ((Observable.absent _).mpr u).trans (absent v).symm

theorem allTables {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) (i : Nat) :
    let a := atInput q M z
    read (state a i)=decode (bits a i) :=
  simultaneous (R:=LogProof.Result (M false) (Contract.input q z))
    (Result.tape q M z (fun _ => Iff.rfl))
    (Coverage.onColumn Result.verified M q z (fun _ => Iff.rfl)) i

def Sees (a : Tree) (y : Word) :=
  ∃ i, run initial (bits a i)=Character.output y

theorem reads (b : Both a R) (s : Numeric.sync a R) (y : Word) :
    Sees a y ↔ ∃ w, R w ∧ Standard.out w=y := by
  constructor
  · rintro ⟨i,e⟩
    have t : read (state a i)=some y :=
      (simultaneous b s i).trans ((Character.checked _ _).mpr e)
    obtain ⟨o,f⟩ := (Observable.readAt _ _).mp t
    exact ⟨_,(b.2 _).2.2.1.mpr ⟨_,Free.path (trajectory (Main.physical b) i).1,o,rfl⟩,f⟩
  · rintro ⟨v,u,rfl⟩
    obtain ⟨j,h⟩ := RawTime.signal b s u
    exact ⟨j,(atSignal h (Nat.le_refl j)).2.1⟩

theorem answer {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) (y : Word) :
    Sees (atInput q M z) y ↔
      ∃ w, LogProof.Result (M false) (Contract.input q z) w ∧ Standard.out w=y :=
  reads (Result.tape q M z (fun _ => Iff.rfl))
    (Coverage.onColumn Result.verified M q z (fun _ => Iff.rfl)) y

theorem universal (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (M : ROM.Machine n) (q : Fin n), ∀ x y,
      y ∈ f x ↔ Sees (tree (file q M) x) y := by
  constructor
  · intro h
    obtain ⟨n,T,q,t⟩ := Main.forward h
    refine ⟨n,Blocks.twin T,q,?_⟩
    intro x y
    obtain ⟨b,s,_⟩ := t.2 x
    rw [reads b s]
    constructor
    · exact fun e => ⟨_,⟨y,e,rfl⟩,Standard.recoverWord y⟩
    · rintro ⟨w,⟨u,e,rfl⟩,rfl⟩
      rw [Standard.recoverWord]
      exact e
  · rintro ⟨n,M,q,h⟩
    apply Syntax.decoded (tree (file q M)) Standard.out
      (Result.prim _).to_comp Standard.outPrim.to_comp
    intro x y
    let z := Standard.input x
    let R := LogProof.Result (M false) (Contract.input q z)
    have b : Both (tree (file q M) x) R := Result.tape q M z (fun _ => Iff.rfl)
    rw [h x y]
    exact (answer q M z y).trans
      (exists_congr (fun w => and_congr_left' (b.2 w).1))

end

#print axioms Fixed50.CellStream.passes
#print axioms Fixed50.CellStream.absent
#print axioms Fixed50.CellStream.atSignal
#print axioms Fixed50.CellStream.simultaneous
#print axioms Fixed50.CellStream.allTables
#print axioms Fixed50.CellStream.reads
#print axioms Fixed50.CellStream.answer
#print axioms Fixed50.CellStream.universal
end Fixed50.CellStream
