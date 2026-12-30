import F50Sharp
import F50AgreementAfter

/- A single date for initialization of the persistent record and both compact
   decoders. No information from the record enters either temporal observer. -/
namespace Fixed50.Recorded
open Bare Relay Free
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame encodeAt)
open Fixed50.Result (tree)
open Fixed50.WordRoot (Program)
open Fixed50.Compact (Chosen Reports Device AtDate)
open Fixed50.ExactDecoders (early complete)
open Fixed50.Observable (state bits decodeBits)
open Fixed50.AgreementAfter (Tail)
open OutputGuard (J)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {c : Code}
  {f : Word →. Word} {x y : Word} {i : Nat}

def Visible (a : Tree) (p v y : Word) (i : Nat) : Prop :=
  ∃ t, Stationary.Stable a p v y i t ∧ Tail a i J ∧
    (∀ j, decodeBits (bits a i ++ bits J j) = some y) ∧
    AtDate early a y i ∧ AtDate complete a y i ∧
    ∀ u, Path a u → Beacon.On u →
      ∃ r, Seam.inspect u = some r ∧ Path J r.clock ∧
        Path (Receipt.extract t) r.carrier ∧ Tail u 0 r.clock ∧
        ∀ j, Seam.inspect (state u j) = some ⟨state r.clock j,r.carrier,r.notes⟩

structure Run (q : Fin n) (T : Tape.TM n) (c : Code) (f : Word →. Word) (x : Word) : Prop where
  full : Sharp.Run q T c f x
  history : let p := file q (Blocks.twin T)
            ∀ y, y ∈ f x ↔ ∃! i, Visible (tree p (frame c x)) p (frame c x) y i

theorem atCode (s : Program q T interpreter)
    (e : interpreter (frame c x) = f x) : Run q T c f x := by
  have h := Sharp.extend (Resolved.run s e)
  refine ⟨h,?_⟩
  intro p y
  have r := AgreementAfter.data s (frame c x) y
  rw [e] at r
  constructor
  · intro d
    obtain ⟨i,t,u,m,b⟩ := r.mp d
    obtain ⟨k,⟨g,l⟩,_⟩ := h.agree y d
    have same : i=k :=
      (g.1.2.2.1 i).mp ((u.2.2.1.2.2.1 i).mpr rfl)
    subst k
    refine ⟨i,⟨t,u,m,b,g,l,?_⟩,?_⟩
    · exact fun _ path on => AgreementAfter.resumed (p:=p) (x:=frame c x) u.1 u.2.1 path on
    · rintro j ⟨z,k,_⟩
      exact (Receipt.unique k.1 u.1).1
  · rintro ⟨i,⟨t,u,m,b,_⟩,_⟩
    exact r.mpr ⟨i,t,u,m,b⟩

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d u : Code),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
      Transport.Interface p d ∧ Exchange.Bidirectional p u ∧
      (∀ c x, Index.number (frame c x)=c ∧ Index.rest (frame c x)=x ∧
        Run q T c (applyCode c) x) ∧
      (∀ k : Device, Chosen k → ∀ f : Word →. Word,
        Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports k (tree p (frame c x)) y) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, Run q T c f x) := by
  obtain ⟨n,T,q,d,u,s,pr,b,g,_,obs,j⟩ := Sharp.fixed
  refine ⟨n,T,q,d,u,s,pr,b,g,?_,obs,?_⟩
  · exact fun c x => ⟨(Index.recover c x).1,(Index.recover c x).2,atCode s (Index.evalAt c x)⟩
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    exact ⟨c,fun x => atCode s (e x)⟩
  · rintro ⟨c,h⟩
    exact (j f).mpr ⟨c,fun x => (h x).full⟩

end
#print axioms Fixed50.Recorded.atCode
#print axioms Fixed50.Recorded.fixed
end Fixed50.Recorded
