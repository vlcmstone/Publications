import F50Results

/- Conditional adapter to the historical seven-root development.
   The parameter "realizes" below is a proof obligation, not a certificate. -/
namespace Fixed50.Single
open Bare Relay Physical
open Nat.Partrec (Code)
noncomputable section

def z (v x : Word) : Word :=
  Standard.input (Index.put v x) ++ [false,true,true]

def startTree (T : Tape.TM 828) (v x : Word) :=
  atInput (0 : Fin 828) (Blocks.twin T) (z v x)

theorem historicalSource :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      WordRoot.SourceLaw q T Index.interpreter := by
  obtain ⟨n,T,q,h⟩ := Fixed50.Universality
  exact ⟨n,T,q,h.1.source⟩

theorem completed (T : Tape.TM 828) (v x : Word) (i : Nat) :
    Observable.read (Observable.state (startTree T v x) i) =
      CellStream.decode (Observable.bits (startTree T v x) i) :=
  (Fixed50.LiteralBoundary.1 0 (Blocks.twin T) (z v x)).2 i

def Raw (T : Tape.TM 828) (v x w : Word) : Prop :=
  LogProof.Result T (Contract.input (0 : Fin 828) (z v x)) w

-- Exact target for the source adapter, not an identification of tree encodings.
def Wraps {n : Nat} (q : Fin n) (A : Tape.TM n)
    (halts : Word → Word → Word → Prop) (compile : Code → Word) : Prop :=
  ∀ c x y, halts (compile c) x y ↔
    LogProof.Result A (Contract.input q (Standard.input (Index.frame c x)))
      (LinearBridge.literal y)

def Realizes (T : Tape.TM 828) (halts : Word → Word → Word → Prop)
    (legal : Word → Prop) : Prop :=
  ∀ v, legal v → ∀ x w, Raw T v x w ↔
    ∃ y, halts v x y ∧ w = LinearBridge.literal y

theorem injectLiteral : Function.Injective LinearBridge.literal := by
  intro u v e
  have h := congrArg Standard.out e
  rw [Standard.recoverWord, Standard.recoverWord] at h
  exact h

theorem compose {n : Nat} {q : Fin n} {A : Tape.TM n}
    {T : Tape.TM 828} {halts : Word → Word → Word → Prop}
    {legal : Word → Prop} {compile : Code → Word}
    (source : WordRoot.SourceLaw q A Index.interpreter)
    (adapter : Wraps q A halts compile) (valid : ∀ c, legal (compile c))
    (realizes : Realizes T halts legal) (c : Code) (x w : Word) :
    Raw T (compile c) x w ↔ Parity.encoded (Index.applyCode c) x w := by
  have eq : ∀ y, halts (compile c) x y ↔ y ∈ Index.applyCode c x := by
    intro y
    rw [adapter c x y, source (Index.frame c x) (LinearBridge.literal y), Index.evalAt]
    constructor
    · rintro ⟨u,h,e⟩
      exact (injectLiteral e).symm ▸ h
    · exact fun h => ⟨y,h,rfl⟩
  rw [realizes _ (valid c) x w]
  exact exists_congr (fun y => and_congr (eq y) Iff.rfl)

theorem functional (T : Tape.TM 828) (v : Word) (f : Word →. Word) (x : Word)
    (h : ∀ w, Raw T v x w ↔ Parity.encoded f x w) :
    Observable.Computes (startTree T v x) f x := by
  have b := Result.tapeOfLaws Reserves.laws (0 : Fin 828) (Blocks.twin T)
    (z v x) (R := Parity.encoded f x) h
  have s := Coverage.tape Reserves.laws T (0 : Fin 828)
    (z v x) (R := Parity.encoded f x) h
  exact Observable.output b s (Assembly.timing f x _ b s)

theorem transfer (T : Tape.TM 828) (compile : Code → Word)
    (h : ∀ c x w, Raw T (compile c) x w ↔ Parity.encoded (Index.applyCode c) x w)
    (f : Word →. Word) :
    Partrec f ↔ ∃ c, ∀ x, Observable.Computes (startTree T (compile c) x) f x := by
  constructor
  · intro hf
    obtain ⟨c,g⟩ := (Index.allPrograms f).mp hf
    refine ⟨c,?_⟩
    intro x
    apply functional T (compile c) f x
    intro w
    have e : Index.applyCode c x = f x := (Index.evalAt c x).symm.trans (g x)
    have r := h c x w
    unfold Parity.encoded at r ⊢
    rw [e] at r
    exact r
  · rintro ⟨c,g⟩
    refine (Index.allPrograms f).mpr ⟨c,fun x => ?_⟩
    rw [Index.evalAt]
    have u := functional T (compile c) (Index.applyCode c) x (h c x)
    exact Part.ext (fun y => (u.decoded y).trans ((g x).decoded y).symm)

end
end Fixed50.Single

namespace Fixed50.Single
open Bare Relay Physical
open Nat.Partrec (Code)
noncomputable section

/-- Only the length of the common file enters the geometric calculation. -/
theorem dimensions (T : Tape.TM 828)
    (h : (file (0 : Fin 828) (Blocks.twin T)).length = 66552) (v x : Word) :
    SizeH.nodes (startTree T v x) = 87619557 + 33696*v.length + 16848*x.length ∧
    height (startTree T v x) = 3999897 + 1560*v.length + 780*x.length := by
  have hp : (Index.put v x).length = 2*v.length+1+x.length := by
    rw [Index.put,List.length_append,Halting.length,List.length_cons,List.length_append]
    omega
  have hz : (z v x).length = 26*(2*v.length+1+x.length+2)+3 := by
    rw [z,List.length_append,Observable.dataWidth,hp]
    rfl
  unfold startTree atInput
  obtain ⟨a,b⟩ := framed (file (0 : Fin 828) (Blocks.twin T)) (z v x)
  rw [h,hz] at a b
  constructor <;> omega

/-- No running hypothesis on T is needed for either specialization. -/
theorem sameTable (T : Tape.TM 828) (v x : Word) :
    Conclusion.Network (0 : Fin 828) (Blocks.twin T) (z v x) ∧
    ∀ i, Observable.read (Observable.state (startTree T v x) i) =
      CellStream.decode (Observable.bits (startTree T v x) i) :=
  ⟨Fixed50.AllTables 0 (Blocks.twin T) (z v x), completed T v x⟩

/-- The compiler and machine are fixed outside the function quantifier.
Both the producer simulation and the source adapter must be supplied. -/
theorem conditional {n : Nat} {q : Fin n} {A : Tape.TM n}
    (T : Tape.TM 828) (halts : Word → Word → Word → Prop)
    (source : WordRoot.SourceLaw q A Index.interpreter)
    (legal : Word → Prop) (compile : Code → Word)
    (adapter : Wraps q A halts compile) (valid : ∀ c, legal (compile c))
    (sim : Realizes T halts legal) :
    ∀ f : Word →. Word, Partrec f ↔ ∃ c, ∀ x,
      Observable.Computes (startTree T (compile c) x) f x :=
  transfer T compile (compose source adapter valid sim)
end
end Fixed50.Single

#print axioms Fixed50.Single.historicalSource
#print axioms Fixed50.Single.completed
#print axioms Fixed50.Single.compose
#print axioms Fixed50.Single.functional
#print axioms Fixed50.Single.transfer
#print axioms Fixed50.Single.dimensions
#print axioms Fixed50.Single.sameTable
#print axioms Fixed50.Single.conditional
