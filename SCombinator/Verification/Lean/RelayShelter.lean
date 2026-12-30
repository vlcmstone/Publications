import RelayFibre

/- Any development of a productive prefix with an external list splits
   into a development of the prefix and one development per slot. -/
namespace Relay.Fibre
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}

theorem Live.ap (h : Live x) (t : Tree) : Live (app x t) := h.extra [t]

theorem apart (h : Live x) (g : Path (app x y) z) :
    ∃ a b, z=app a b ∧ Path x a ∧ Path y b := by
  generalize e : app x y=t at g
  induction g generalizing x y with
  | nil => exact ⟨_,_,e.symm,.nil _,.nil _⟩
  | more f _ ih =>
    subst_vars
    cases f with
    | here =>
      have d := h.wide
      simp [ar] at d
    | left _ d =>
      have p := Path.more d (.nil _)
      obtain ⟨_,_,rfl,i,j⟩ := ih (h.down p) rfl
      exact ⟨_,_,rfl,p.trans i,j⟩
    | right _ d =>
      obtain ⟨_,_,rfl,i,j⟩ := ih h rfl
      exact ⟨_,_,rfl,i,.more d j⟩

theorem separate (h : Live x) (f : Path (chain x r) y) :
    ∃ a s, y=chain a s ∧ Path x a ∧ Rel r s := by
  induction r generalizing x with
  | nil => exact ⟨_,[],rfl,f,.nil⟩
  | cons t r ih =>
    obtain ⟨a,s,rfl,p,q⟩ := ih (h.ap t) f
    obtain ⟨_,_,rfl,j,k⟩ := apart h p
    exact ⟨_,_::s,rfl,j,.cons k q⟩

theorem pair (h : Live a) (f : Path (Service.duo a b r) y) :
    ∃ d e s, y=Service.duo d e s ∧ Path a d ∧ Path b e ∧ Rel r s := by
  obtain ⟨_,_,rfl,p,q⟩ := separate (h.ap b) f
  obtain ⟨_,_,rfl,j,k⟩ := apart h p
  exact ⟨_,_,_,rfl,j,k,q⟩

theorem readTail (g : Markers.Detached r ids) (k : 8∉ids) (f : Rel r s) (x : Tree) :
    Look.scan (chain x s)=(ids++(Look.scan x).1,(Look.scan x).2) := by
  induction g generalizing x s with
  | nil => cases f; simp [chain]
  | live i y p z m _ ih =>
    cases f with
    | cons h j =>
      have d : i≠8 := by intro e; subst i; simp at k
      rw [Look.cons,ih (fun u => k (List.mem_append_left _ u)) j,Look.scan,Markers.exactNote i m y p z h]
      simp [d]
  | skip i y z _ ih =>
    cases f with
    | cons h j =>
      rw [Look.cons,ih k j,Look.scan,Markers.none (fun n => Markers.bad i n y z h)]
  | admin a t q _ ih =>
    cases f with
    | cons h j =>
      rw [Look.cons,ih k j,Look.scan,Markers.none (fun n => Markers.ignore n (Markers.forever h t q))]

theorem firstTag (g : Markers.Detached (x::r) ids) (f : Path x y) :
    Markers.note y=Markers.note x := by
  cases g with
  | live i a p z h _ =>
    rw [Markers.exactNote i h a p z f,Markers.exactNote i h a p z (.nil _)]
  | skip i a z _ =>
    rw [Markers.none (fun j => Markers.bad i j a z f),Markers.none (fun j => Markers.bad i j a z (.nil _))]
  | admin _ t q _ =>
    rw [Markers.none (fun j => Markers.ignore j (Markers.forever f t q)),
      Markers.none (fun j => Markers.ignore j q)]

theorem held (k : 8∉ids) (g : Look.Hinge r ids) (o : Detach.Both r (ids++[8]) [])
    (f : Rel r s) (a b : Tree) :
    Look.scan (Service.duo a b s)=(ids,some (app a b)) := by
  obtain ⟨x,l,rfl,j,z⟩ := g
  cases f with
  | cons h f =>
    unfold Service.duo
    rw [Look.cons,readTail z.1 k f,Look.scan,firstTag o.1 h,j]
    simp

#print axioms Relay.Fibre.apart
#print axioms Relay.Fibre.separate
#print axioms Relay.Fibre.pair
#print axioms Relay.Fibre.readTail
#print axioms Relay.Fibre.firstTag
#print axioms Relay.Fibre.held
end Relay.Fibre
