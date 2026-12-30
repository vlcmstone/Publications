import F50Source
import F50Observable
import F50Unified

/- One single source table, selected outside the quantifier over inputs.
   The production of a seed from BOTH a file and an input is primitive
   recursive even for files which are not well formed. -/
namespace Fixed50.Candidate
open Bare Relay Free Physical
open Fixed50.Result (tree)
open Fixed50.Observable (Computes)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def inputCode (p x : Word) := Syntax.code (tree p x)

theorem framePrim : Primrec₂ (fun p x : Word => channel p (Standard.input x)) :=
  Primrec.list_append.comp (Input.primRaw.comp Primrec.fst)
    (Primrec.list_cons.comp (.const false)
      ((Input.primRaw.comp LinearBridge.primLiteral).comp Primrec.snd))

theorem uniform : Primrec₂ inputCode := Physical.encoder.comp₂ framePrim

def compile (A : Source.Code) (x : Word) := inputCode (Source.serialize A) x
theorem compiler : Primrec₂ compile :=
  (uniform.comp (Source.primFile.comp Primrec.fst) Primrec.snd).to₂
theorem compiled {n} (q : Fin n) (T : Tape.TM n) (x : Word) :
    compile (Source.listing q T) x = Syntax.code (tree (file q (Blocks.twin T)) x) := by
  rw [compile,Source.exactFile]; rfl

theorem literalCode (p x : Word) :
    inputCode p x = Input.intro store ++
      (Input.raw p ++ false::Input.raw (LinearBridge.literal x)).flatMap
        (Blocks.slice .balanced) ++ Syntax.code Z :=
  Physical.substitution (channel p (Standard.input x))

structure SameSeed {n : Nat} (q : Fin n) (T : Tape.TM n) (f : Word →. Word)
    (x : Word) : Prop where
  compiledSeed : compile (Source.listing q T) x = Syntax.code (tree (file q (Blocks.twin T)) x)
  program : (file q (Blocks.twin T)).length = 4*n + 4*Source.mass (Source.listing q T)
  folded : let p := file q (Blocks.twin T)
           tree p x=outer ((channel p (Standard.input x)).foldr bit Z)
  size : let p := file q (Blocks.twin T)
         SizeH.nodes (tree p x)=1315677+1296*p.length+16848*(x.length+2) ∧
         height (tree p x)=4347+60*p.length+780*(x.length+2)
  loading : let p := file q (Blocks.twin T)
            Quiet (start p (Standard.input x)) (preamble p) (scan p (Standard.input x)) ∧
              (preamble p).length = 2*p.length+2 ∧ keep (preamble p)=[50] ∧ 8 ∉ preamble p
  functional : Computes (tree (file q (Blocks.twin T)) x) f x
  branching : Unified.Bundle q (Blocks.twin T) (Standard.input x)

def Realizes (f : Word →. Word) :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), ∀ x : Word, SameSeed q T f x

theorem criterion (f : Word →. Word) : Partrec f ↔ Realizes f := by
  constructor
  · intro h
    obtain ⟨n,T,q,s⟩ := (Observable.universal f).mp h
    refine ⟨n,T,q,?_⟩
    intro x
    obtain ⟨folded,size,height,g⟩ := s x
    exact ⟨compiled q T x,Source.programLength q T,folded,⟨size,height⟩,Fixed50.loading _ _,g,
      Unified.everyTable q (Blocks.twin T) (Standard.input x)⟩
  · rintro ⟨n,T,q,g⟩
    apply (Observable.universal f).mpr
    refine ⟨n,T,q,?_⟩
    intro p x
    exact ⟨(g x).folded,(g x).size.1,(g x).size.2,(g x).functional⟩

theorem fixed50 : Primrec₂ compile ∧ Primrec₂ inputCode ∧
    (∀ p x, inputCode p x=Input.intro store ++
      (channel p (Standard.input x)).flatMap (Blocks.slice .balanced) ++ Syntax.code Z) ∧
    ∀ f : Word →. Word, Partrec f ↔ Realizes f :=
  ⟨compiler,uniform,literalCode,criterion⟩

end

#print axioms Fixed50.Candidate.framePrim
#print axioms Fixed50.Candidate.uniform
#print axioms Fixed50.Candidate.compiler
#print axioms Fixed50.Candidate.compiled
#print axioms Fixed50.Candidate.literalCode
#print axioms Fixed50.Candidate.criterion
#print axioms Fixed50.Candidate.fixed50
end Fixed50.Candidate
