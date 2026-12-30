import F50CompilerBack

/- Translation in both directions. The return map preserves the
   observable graph, including undefined inputs. It need not preserve steps or signals. -/
namespace Fixed50.Exchange
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (represents applyCode frame cap)
open Fixed50.Measured (Sees)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

variable {p : Word} {u : Code}

def transfer (u : Code) (k : Key) := cap (specialize u k)

theorem primTransfer (u : Code) : Primrec (transfer u) := capPrim.comp (prim u)
theorem freeTransfer {j k : Key} {x y : Word} (h : transfer u j ++ x=transfer u k ++ y) :
    j=k ∧ x=y :=
  ⟨injective u (separated h).1,(separated h).2⟩

theorem normalize (h : Index.AllCodes p) (e : Uniform u) (k : Key) :
    act (p,transfer u k)=act k := by
  rw [transfer,chosen h]
  exact funext (Index.resultOf (e k))

theorem operational (h : Index.AllCodes p) (e : Uniform u) (k : Key) (x y : Word) :
    Sees (tree p (transfer u k ++ x)) y ↔ Sees (tree k.1 (k.2++x)) y := by
  rw [← Measured.graph,← Measured.graph]
  change y ∈ act (p,transfer u k) x ↔ y ∈ act k x
  rw [normalize h e]

theorem reverse (h : Uniform u) (k : Key) : Partrec (act k) :=
  (Index.exactIndex _).mpr ⟨_,h k⟩

theorem every (h : Index.AllCodes p) (e : Uniform u) (f : Word →. Word) :
    Partrec f ↔ ∃ v, act (p,v)=f := by
  constructor
  · intro j
    obtain ⟨c,r⟩ := Index.indexOf j
    exact ⟨cap c,(chosen h c).trans (funext (Index.resultOf r))⟩
  · rintro ⟨v,rfl⟩
    exact reverse e _

theorem bySteps (h : Index.AllCodes p) (e : Uniform u) (f : Word →. Word) :
    Partrec f ↔ ∃ v, ∀ x y, y ∈ f x ↔ Sees (tree p (v++x)) y := by
  rw [every h e]
  apply exists_congr
  intro v
  constructor
  · rintro rfl x y
    exact Measured.graph _ _
  · intro g
    exact funext (fun x => Part.ext (fun y =>
      (Measured.graph _ _).trans (g x y).symm))

structure Bidirectional (p : Word) (u : Code) : Prop where
  forward : ∀ c, act (p,cap c)=applyCode c
  backward : Uniform u
  effective : Primrec (specialize u) ∧ Primrec cap ∧ Primrec (transfer u)
  framed : ∀ (j k : Key) (x y : Word), transfer u j ++ x=transfer u k ++ y → j=k ∧ x=y
  simulation : ∀ k, act (p,transfer u k)=act k
  functions : ∀ f : Word →. Word, Partrec f ↔ ∃ v, act (p,v)=f
  graphs : ∀ f : Word →. Word, Partrec f ↔ ∃ v, ∀ x y, y ∈ f x ↔ Sees (tree p (v++x)) y

theorem assemble (h : Index.AllCodes p) (e : Uniform u) : Bidirectional p u :=
  ⟨chosen h,e,⟨prim u,capPrim,primTransfer u⟩,
    fun _ _ _ _ z => freeTransfer z,normalize h e,every h e,bySteps h e⟩

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (u : Code),
      let p := file q (Blocks.twin T)
      (∀ w, Candidate.SameSeed q T Index.interpreter w) ∧ Bidirectional p u := by
  obtain ⟨u,e⟩ := back
  obtain ⟨n,T,q,_,s,h,_⟩ := Index.oneTable
  exact ⟨n,T,q,u,s,assemble h e⟩

end

#print axioms Fixed50.Exchange.primTransfer
#print axioms Fixed50.Exchange.freeTransfer
#print axioms Fixed50.Exchange.normalize
#print axioms Fixed50.Exchange.operational
#print axioms Fixed50.Exchange.reverse
#print axioms Fixed50.Exchange.every
#print axioms Fixed50.Exchange.bySteps
#print axioms Fixed50.Exchange.assemble
#print axioms Fixed50.Exchange.fixed
end Fixed50.Exchange
