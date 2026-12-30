import F50Transport

/- Projecting a known computation onto one observation suffices for
   the converse on a fixed family. No promise on the proposed graph. -/
namespace Fixed50.Transport
open Bare Relay Free
open Fixed50.Observable (Computes StreamGraph read)
open Fixed50.Index (AllCodes frame)
open Fixed50.Result (tree)
open Nat.Partrec (Code)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α β : Type} [Primcodable α] [Primcodable β]

def Sound (R : Tree → Word → Prop) : Prop :=
  ∀ {a : Tree} {f : Word →. Word} {x}, Computes a f x → ∀ y, y ∈ f x ↔ R a y
def stream (a : Tree) (y : Word) :=
  ∃ k, Observable.run Observable.initial (Observable.bits a k)=Character.output y
def free (a : Tree) (y : Word) := ∃ t, Path a t ∧ read t=some y
def pair (a : Tree) (y : Word) :=
  ∃ i t, orbit a i=some t ∧ LeftmostH.iter a i=some t ∧ read t=some y
theorem soundStream : Sound stream := fun h => h.finiteState
theorem soundFree : Sound free := fun h => h.unrestricted
theorem soundPair : Sound pair := fun h => h.decoded

def accepts (R : Tree → Word → Prop) (a : Tree) (z : Part Word) :=
  ∀ y, y ∈ z ↔ R a y

theorem graph {p : Word} (h : AllCodes p) {R : Tree → Word → Prop} (j : Sound R)
    (f : Word →. Word) :
    Partrec f ↔ ∃ c : Code, ∀ x, accepts R (tree p (frame c x)) (f x) := by
  constructor
  · intro a
    obtain ⟨c,g⟩ := (Index.indexedFunction h f).mp a
    exact ⟨c,fun x => j (g x)⟩
  · rintro ⟨c,g⟩
    exact (Index.sectionRec c).of_eq (fun x =>
      Part.ext (fun y => (j (h c x) y).trans (g x y).symm))

theorem graphTyped {p d} (h : Ready p d) {R : Tree → Word → Prop} (j : Sound R)
    (f : α →. β) :
    Partrec f ↔ ∃ c : Code, ∀ x, accepts R (target p d c x) (Typed.represented f x) := by
  constructor
  · intro a
    obtain ⟨c,g⟩ := (typed h f).mp a
    refine ⟨c,fun x => ?_⟩
    have e : Computes _ (fun _ => Typed.represented f x) [] := g x
    exact j e
  · rintro ⟨c,g⟩
    apply Typed.cancel
    apply (numericRec c).of_eq
    intro x
    have e : Computes _ (fun _ => numeric c x) [] := atInput h c x
    exact Part.ext (fun y => (j e y).trans (g x y).symm)

theorem byParity {p : Word} (h : AllCodes p) (f : Word →. Word) :
    Partrec f ↔ ∃ c : Code, ∀ x, StreamGraph (tree p (frame c x)) (fun y => y ∈ f x) :=
  graph h soundStream f

theorem byFree {p : Word} (h : AllCodes p) (f : Word →. Word) :
    Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔ ∃ t, Path (tree p (frame c x)) t ∧ read t=some y :=
  graph h soundFree f

end

#print axioms Fixed50.Transport.soundStream
#print axioms Fixed50.Transport.soundFree
#print axioms Fixed50.Transport.soundPair
#print axioms Fixed50.Transport.graph
#print axioms Fixed50.Transport.graphTyped
#print axioms Fixed50.Transport.byParity
#print axioms Fixed50.Transport.byFree
end Fixed50.Transport
