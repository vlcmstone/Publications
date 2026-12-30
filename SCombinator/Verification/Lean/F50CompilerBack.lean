import F50Evaluation
import F50OneTable

/- A file and any data prefix can be specialized into a numerical
   index uniformly. No well-formedness check or halting test is used. -/
namespace Fixed50.Exchange
open Bare Relay
open Nat.Partrec (Code)
open Encodable (encode encodek)
open Fixed50.Measured (answer evaluate)
open Fixed50.Index (represents applyCode frame cap)
open Fixed50.Observable (Computes)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

abbrev Key := Word × Word
def act (k : Key) (x : Word) : Part Word := evaluate k.1 (k.2++x)
def specialize (u : Code) (k : Key) := Code.curry u (encode k)
def Uniform (u : Code) := ∀ k, represents (specialize u k) (act k)

theorem prim (u : Code) : Primrec (specialize u) :=
  Code.primrec₂_curry.comp (.const u) Primrec.encode
theorem injective (u : Code) : Function.Injective (specialize u) := by
  intro k j e
  exact Encodable.encode_injective (Code.curry_inj e).2

theorem primitive :
    Primrec (fun a : Key × Word => Syntax.code (tree a.1.1 (a.1.2++a.2))) :=
  Candidate.uniform.comp (Primrec.fst.comp .fst)
    (Primrec.list_append.comp (Primrec.snd.comp .fst) .snd)

theorem joint : Partrec (fun a : Key × Word => act a.1 a.2) :=
  Measured.partialReader (fun a : Key × Word => tree a.1.1 (a.1.2++a.2))
    primitive.to_comp
theorem back : ∃ u, Uniform u := by
  have h := joint
  unfold Partrec at h
  obtain ⟨u,e⟩ := Code.exists_code.mp h
  refine ⟨u,fun k x => ?_⟩
  rw [specialize,Code.eval_curry,← Encodable.encode_prod_val,e]
  simp only [encodek,Part.coe_some,Part.bind_some]

theorem agrees {a : Tree} {f : Word →. Word} {x : Word}
    (h : Computes a f x) : answer a=f x := by
  apply Part.ext
  intro y
  have d := h.finiteState y
  simp only [Observable.inputOnly h.active] at d
  exact (Measured.graph a y).trans ((Measured.observes a y).trans d.symm)

theorem capPrim : Primrec cap :=
  Primrec.list_append.comp
    (Halting.unaryPrim.comp (Primrec.list_length.comp (Index.digitsPrim.comp Primrec.encode)))
    (Primrec.list_cons.comp (.const true) (Index.digitsPrim.comp Primrec.encode))
theorem onInput (c : Code) (x : Word) : cap c ++ x=frame c x := by
  simp [cap,frame,Index.put,List.append_assoc]

theorem separated {c d : Code} {x y : Word} (h : cap c ++ x=cap d ++ y) :
    c=d ∧ x=y := by
  rw [onInput,onInput] at h
  obtain ⟨p,q⟩ := Index.recover c x
  rw [h] at p q
  exact ⟨p.symm.trans (Index.recover d y).1,q.symm.trans (Index.recover d y).2⟩

theorem chosen {p : Word} (h : Index.AllCodes p) (c : Code) :
    act (p,cap c)=applyCode c := by
  funext x
  change answer (tree p (cap c ++ x))=_
  rw [onInput]
  exact agrees (h c x)

end

#print axioms Fixed50.Exchange.prim
#print axioms Fixed50.Exchange.injective
#print axioms Fixed50.Exchange.primitive
#print axioms Fixed50.Exchange.joint
#print axioms Fixed50.Exchange.back
#print axioms Fixed50.Exchange.agrees
#print axioms Fixed50.Exchange.capPrim
#print axioms Fixed50.Exchange.onInput
#print axioms Fixed50.Exchange.separated
#print axioms Fixed50.Exchange.chosen
end Fixed50.Exchange
