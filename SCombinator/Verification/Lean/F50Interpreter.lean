import F50Index
import F50Observable

/- One word interpreter on code/data frames. Natural outputs
   outside the word encoding denote undefined results, not the empty word. -/
namespace Fixed50.Index
open Relay
open Nat.Partrec (Code)
open Encodable (encode decode encodek)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def unpack (n : Nat) : Part Word := Part.ofOption (decode (α:=Word) n)
def applyCode (c : Code) (x : Word) : Part Word :=
  (Code.eval c (encode x)).bind unpack
def interpreter (w : Word) : Part Word := applyCode (number w) (rest w)
def represents (c : Code) (f : Word →. Word) :=
  ∀ x, Code.eval c (encode x)=(f x).map encode

theorem unpackRec : Partrec unpack :=
  Computable.ofOption (Computable.decode (α:=Word))
theorem interpreterRec : Partrec interpreter := by
  have n : Computable (fun w : Word => encode (rest w)) :=
    (Primrec.encode.comp restPrim).to_comp
  exact (Code.eval_part.comp numberPrim.to_comp n).bind
    (g:=fun (_ : Word) m => unpack m)
    (Partrec.comp unpackRec Computable.snd).to₂
theorem evalAt (c : Code) (x : Word) :
    interpreter (frame c x)=applyCode c x := by
  rw [interpreter,(recover c x).1,(recover c x).2]
theorem sectionRec (c : Code) : Partrec (applyCode c) := by
  have h : Primrec (frame c) :=
    framePrim.comp (.const c) Primrec.id
  exact (Partrec.comp interpreterRec h.to_comp).of_eq (evalAt c)

theorem indexOf {f : Word →. Word} (h : Partrec f) : ∃ c, represents c f := by
  unfold Partrec at h
  obtain ⟨c,e⟩ := Code.exists_code.mp h
  refine ⟨c,fun x => ?_⟩
  rw [e]
  simp only [encodek,Part.coe_some,Part.bind_some]

theorem resultOf {f : Word →. Word} {c : Code} (h : represents c f) (x : Word) :
    applyCode c x=f x := by
  rw [applyCode,h x,Part.bind_map]
  have left (y : Word) : unpack (encode y)=Part.some y := by
    rw [unpack,encodek]; rfl
  simp only [left,Part.bind_some_right]

theorem exactIndex (f : Word →. Word) : Partrec f ↔ ∃ c, represents c f := by
  refine ⟨indexOf,?_⟩
  rintro ⟨c,h⟩
  exact (sectionRec c).of_eq (resultOf h)

theorem allPrograms (f : Word →. Word) :
    Partrec f ↔ ∃ c, ∀ x, interpreter (frame c x)=f x := by
  constructor
  · intro a
    obtain ⟨c,g⟩ := indexOf a
    exact ⟨c,fun x => (evalAt c x).trans (resultOf g x)⟩
  · rintro ⟨c,h⟩
    exact (sectionRec c).of_eq (fun x => (evalAt c x).symm.trans (h x))

end

#print axioms Fixed50.Index.unpackRec
#print axioms Fixed50.Index.interpreterRec
#print axioms Fixed50.Index.evalAt
#print axioms Fixed50.Index.sectionRec
#print axioms Fixed50.Index.indexOf
#print axioms Fixed50.Index.resultOf
#print axioms Fixed50.Index.exactIndex
#print axioms Fixed50.Index.allPrograms
end Fixed50.Index
