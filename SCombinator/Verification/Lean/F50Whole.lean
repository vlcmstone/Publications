import F50Network
import F50AllTypes
import F50LoadingCost
import F50Exchange
import F50Interfaces

/- Exactly one physical table can also serve as a universal interpreter.
   The numerical index is passed as a self-delimiting prefix of the
   ordinary data. No choice of a second table is needed by either reader. -/
namespace Fixed50.Conclusion
open Bare Relay Free Physical
open Nat.Partrec (Code)
open Fixed50.Index (frame digits headWord letter encodeAt)
open Fixed50.Result (tree)
open Fixed50.Observable (Computes StreamGraph)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

structure Indexed {n : Nat} (q : Fin n) (T : Tape.TM n) (c : Code)
    (f : Word →. Word) (x : Word) : Prop where
  same : Candidate.SameSeed q T Index.interpreter (frame c x)
  computes : Computes (tree (file q (Blocks.twin T)) (frame c x)) f x
  multiway : Network q (Blocks.twin T) (Standard.input (frame c x))
  exactSeed : let p := file q (Blocks.twin T)
              tree p (frame c x)=atInput q (Blocks.twin T) (Standard.input (frame c x))
  split : let p := file q (Blocks.twin T)
          tree p (frame c x)=outer ((headWord p c).foldr bit ((x.flatMap letter).foldr bit Z))
  lengths : let p := file q (Blocks.twin T)
            let a := tree p (frame c x)
            SizeH.nodes a=1315677+1296*p.length+16848*(2*(digits c).length+3+x.length) ∧
            height a=4347+60*p.length+780*(2*(digits c).length+3+x.length)

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {d : Code}

theorem indexed (h : ∀ w, Candidate.SameSeed q T Index.interpreter w)
    {c : Code} {f : Word →. Word} {x : Word}
    (b : Computes (tree (file q (Blocks.twin T)) (frame c x)) f x) :
    Indexed q T c f x :=
  ⟨h _,b,network _ _ _,rfl,Index.indexedFold _ _ _,Index.indexedSize _ _ _⟩

theorem exactIndexed (h : ∀ w, Candidate.SameSeed q T Index.interpreter w)
    (r : Transport.Interface (file q (Blocks.twin T)) d) (f : Word →. Word) :
    Partrec f ↔ ∃ c, ∀ x, Indexed q T c f x := by
  constructor
  · intro j
    obtain ⟨c,v⟩ := (r.binary f).mp j
    exact ⟨c,fun x => indexed h (v x)⟩
  · rintro ⟨c,v⟩
    exact (r.binary f).mpr ⟨c,fun x => (v x).computes⟩

theorem fixed50 :
    (∀ w, seed w=outer (w.foldr bit Z) ∧
      SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
    Weak.Bounds ∧ Primrec₂ Candidate.compile ∧ Primrec₂ Candidate.inputCode ∧
    (∀ f : Word →. Word, Partrec f ↔ Candidate.Realizes f) ∧
    (∀ f : Word →. Word, Partrec f ↔ ∃ p, ∀ x y, y ∈ f x ↔ Measured.Sees (tree p x) y) ∧
    (∀ (n : Nat) (q : Fin n) (M : ROM.Machine n) (z : Word), Network q M z) ∧
    (∀ (p z : Word) (i : Nat) (x : Tree),
      (orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x) →
      Beacon.On x → 13+(p.length+1)*(27016+10332*p.length+560*z.length) ≤ i) ∧
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d u : Code),
      let p := file q (Blocks.twin T)
      Primrec₂ (encodeAt p) ∧ Transport.Interface p d ∧ Exchange.Bidirectional p u ∧
      (∀ c x, Indexed q T c (Index.applyCode c) x) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c, ∀ x, Indexed q T c f x) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x,
        StreamGraph (tree p (frame c x)) (fun y => y ∈ f x)) := by
  obtain ⟨v,e⟩ := Exchange.back
  obtain ⟨n,T,q,d,h,u,r⟩ := Transport.fixed
  exact ⟨fun w => ⟨Physical.fold w,Physical.measures w⟩,
    Weak.limits,Candidate.compiler,Candidate.uniform,Candidate.criterion,Measured.actual,
    fun _ => network,fun _ _ _ _ e b => Price.lowerSignal e b,
    n,T,q,d,v,u,r,Exchange.assemble r.chosen.1 e,
    fun c x => indexed h (r.chosen.1 c x),exactIndexed h r,r.parity⟩

end

#print axioms Fixed50.Conclusion.indexed
#print axioms Fixed50.Conclusion.exactIndexed
#print axioms Fixed50.Conclusion.fixed50
end Fixed50.Conclusion
