import F50OneTable
import RelayTypedGraph

/- Only the semantic lemmas of Relay.Typed are used. The S0
   constructor, signal, and time graph are never invoked here. -/
namespace Fixed50.Transport
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (AllCodes frame represents)
open Fixed50.Result (tree)
open Fixed50.Observable (Computes)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {α β : Type} [Primcodable α] [Primcodable β]

def key (d c : Code) (x : α) := frame d (Universal.feed (Typed.adapt c) (Typed.send x))
def target (p : Word) (d c : Code) (x : α) := tree p (key d c x)
def numeric (c : Code) (x : α) := (Code.eval c (Encodable.encode x)).map Typed.digits
def Witness (t : Tree) (r : Part Word) := Computes t (fun _ => r) []
def Ready (p : Word) (d : Code) := AllCodes p ∧ represents d Description.universal

theorem keyPrim (d : Code) : Primrec₂ (key (α:=α) d) := by
  have a : Primrec (frame d) := Index.framePrim.comp (.const d) Primrec.id
  have b : Primrec₂ (fun c (x : α) => Universal.feed (Typed.adapt c) (Typed.send x)) :=
    Universal.feedPrim.comp (Typed.syntactic.comp .fst) (Typed.sendPrim.comp .snd)
  exact a.comp₂ b

theorem uniform (p : Word) (d : Code) :
    Primrec₂ (fun c (x : α) => Syntax.code (target p d c x)) :=
  (Result.prim p).comp₂ (keyPrim d)

theorem atInput {p d} (h : Ready p d) (c : Code) (x : α) :
    Witness (target p d c x) (numeric c x) := by
  have e : Index.applyCode d (Universal.feed (Typed.adapt c) (Typed.send x))=numeric c x := by
    rw [Index.resultOf h.2,Universal.feed,Description.decompose,Typed.send,Typed.run]; rfl
  exact Index.rebase (h.1 d (Universal.feed (Typed.adapt c) (Typed.send x)))
    (g:=fun _ => numeric c x) (y:=[]) e

theorem unique {t : Tree} {r s : Part Word} (a : Witness t r) (b : Witness t s) : r=s :=
  Part.ext (fun y => (a.decoded y).trans (b.decoded y).symm)

theorem numericRec (c : Code) : Partrec (numeric (α:=α) c) :=
  (Code.eval_part.comp (Computable.const c) Primrec.encode.to_comp).map
    (g:=fun (_ : α) n => Typed.digits n) (Typed.writePrim.to_comp.comp Computable.snd).to₂

theorem typed {p d} (h : Ready p d) (f : α →. β) :
    Partrec f ↔ ∃ c : Code, ∀ x, Witness (target p d c x) (Typed.represented f x) := by
  constructor
  · intro j
    obtain ⟨c,e⟩ := Typed.choose j
    refine ⟨c,fun x => ?_⟩
    have r : numeric c x=Typed.represented f x := by
      rw [numeric,e x,Part.map_map]; rfl
    rw [← r]
    exact atInput h c x
  · rintro ⟨c,a⟩
    exact Typed.cancel ((numericRec c).of_eq (fun x => unique (atInput h c x) (a x)))

theorem dimension (p : Word) (d c : Code) (x : α) :
    let a := target p d c x
    let l := 2*(Index.digits d).length+2*Typed.span (Typed.adapt c)+
      (Encodable.encode x+1).log2+4
    SizeH.nodes a=1315677+1296*p.length+16848*l ∧
    Physical.height a=4347+60*p.length+780*l := by
  have e := Index.indexedSize p d (Universal.feed (Typed.adapt c) (Typed.send x))
  rw [Universal.length,Typed.send,Typed.width] at e
  dsimp only [target,key,Typed.span,Typed.send] at *
  obtain ⟨size,depth⟩ := e
  constructor <;> omega

end

#print axioms Fixed50.Transport.keyPrim
#print axioms Fixed50.Transport.uniform
#print axioms Fixed50.Transport.atInput
#print axioms Fixed50.Transport.unique
#print axioms Fixed50.Transport.numericRec
#print axioms Fixed50.Transport.typed
#print axioms Fixed50.Transport.dimension
end Fixed50.Transport
