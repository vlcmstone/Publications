import F50BinaryHard
import F50Readback

/- The TM and one additional numerical code precede the types. In the
   primary (word) statement no representation of input or output words
   by the external caller is required. The optional typed interface
   encodes the result explicitly and quantifies over all observed words. -/
namespace Fixed50.Transport
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (AllCodes frame represents)
open Fixed50.Result (tree)
open Fixed50.Observable (Computes StreamGraph)
open Fixed50.Hardness (Signals validation visible flatFree)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

structure Interface (p : Word) (d : Code) : Prop where
  chosen : Ready p d
  binary : ∀ f : Word →. Word, Partrec f ↔
    ∃ c : Code, ∀ x, Computes (tree p (frame c x)) f x
  parity : ∀ f : Word →. Word, Partrec f ↔
    ∃ c : Code, ∀ x, StreamGraph (tree p (frame c x)) (fun y => y ∈ f x)
  encoderPrim : ∀ (α : Type) [Primcodable α],
    Primrec₂ (fun c (x : α) => Syntax.code (target p d c x))
  values : ∀ (α β : Type) [Primcodable α] [Primcodable β] (f : α →. β),
    Partrec f ↔ ∃ c : Code, ∀ x, Witness (target p d c x) (Typed.represented f x)
  temporal : ∀ (α β : Type) [Primcodable α] [Primcodable β] (f : α →. β),
    Partrec f ↔ ∃ c : Code, ∀ x, StreamGraph (target p d c x)
      (fun y => y ∈ Typed.represented f x)
  stopping : ∀ c, Signals (instanceAt p d c) (Code.eval c 0).Dom
  impossible : Hard p d Total.Occurs ∧ Hard p d validation ∧
    Hard p d visible ∧ Hard p d flatFree

theorem assemble {p : Word} {d : Code} (h : Ready p d) : Interface p d := by
  refine ⟨h,Index.indexedFunction h.1,byParity h.1,?_,?_,?_,reduction h,barriers h⟩
  · intro α _
    exact uniform p d
  · intro α β _ _ f
    exact typed h f
  · intro α β _ _ f
    exact graphTyped h soundStream f

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d : Code),
      let p := file q (Blocks.twin T)
      (∀ w, Candidate.SameSeed q T Index.interpreter w) ∧
      Primrec₂ (Index.encodeAt p) ∧ Interface p d := by
  obtain ⟨n,T,q,u,v,g,_⟩ := Index.oneTable
  obtain ⟨d,a⟩ := Index.indexOf Description.computable
  exact ⟨n,T,q,d,v,u,assemble ⟨g,a⟩⟩

end

#print axioms Fixed50.Transport.assemble
#print axioms Fixed50.Transport.fixed
end Fixed50.Transport
