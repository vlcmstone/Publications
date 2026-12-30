import RelayPreview
import RelayPhysicalView

/- Both versions use this same observer. Version, initial state and
   tape are read before any projection, from the received tree. -/
namespace Relay.Focus
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open Early (Patch localRead)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree}
  {s r : Bits} {e : Label n} {d : Option (Label n)} {k m : Nat}

def poll (n k : Nat) (x : Tree) (s : Bits) : Option (Option (Label n)) :=
  match Separation.readRaw x with
  | none => some none
  | some (v,_,_) =>
    match Extract.read v n x with
    | none => some none
    | some (j,w) =>
      if h : j<n then
        let p : Fin n := ⟨j,h⟩
        localRead p k x (Contract.input p w) s
      else some none

/-- Mathematical value of the evaluator on its domain. On the promised
    cone every address has an answer, possibly an empty observation. -/
noncomputable def W (n : Nat) (x : Tree) (s : Bits) : Option (Label n) := by
  classical
  exact if h : ∃ d, ∃ k, poll n k x s=some d then h.choose else none

theorem header (h : Path (seed v p M w) x) (k : Nat) (s : Bits) :
    poll n k x s=localRead p k x (Contract.input p w) s := by
  unfold poll
  rw [Separation.physical v p M w h]
  dsimp only
  rw [Extract.physical v p M w x h]
  simp only [dite_eq_left p.isLt]

theorem realize (h : Path (seed v p M w) x) : ∃! y, Patch x y :=
  Early.original (Canopy.certified v) p M (Blocks.trailer p) w h

theorem computed (h : Path (seed v p M w) x) (f : Patch x y) (s : Bits) :
    (∃ k, poll n k x s=some d) ↔ observe n y s=d := by
  simp only [header h,Fibre.knows v p M w (h.trans f.path)]
  exact f.exact

theorem equal (h : Path (seed v p M w) x) (f : Patch x y) : W n x=observe n y := by
  funext s
  have t : ∃ d, ∃ k, poll n k x s=some d := ⟨_,(computed h f s).mpr rfl⟩
  rw [W,dite_eq_left t]
  exact ((computed h f s).mp t.choose_spec).symm

theorem total (h : Path (seed v p M w) x) :
    (∃ k, ∀ m ≥ k, ∀ s, poll n m x s=some (W n x s)) ∧
    ∀ s d, (∃ k, poll n k x s=some d) ↔ W n x s=d := by
  obtain ⟨y,f,_⟩ := realize h
  obtain ⟨k,g⟩ := f.adequate p
  rw [equal h f]
  refine ⟨⟨k,?_⟩,fun s _ => computed h f s⟩
  intro m r s
  rw [header h,Fibre.knows v p M w (h.trans f.path)]
  exact g m r _ _

theorem material (h : Path (seed v p M w) x) :
    ∃ y, Path x y ∧ W n x=observe n y ∧ W n y=W n x := by
  obtain ⟨y,f,_⟩ := realize h
  exact ⟨y,f.path,equal h f,(equal (h.trans f.path) f.settled).trans (equal h f).symm⟩

theorem includes (h : Path (seed v p M w) x) (q : observe n x s=some e) :
    W n x s=some e := by
  obtain ⟨y,f,_⟩ := realize h
  rw [equal h f]
  exact (Report.sound h q).2 y f.path

theorem sound (h : Path (seed v p M w) x) (q : W n x s=some e) :
    Forest.source M s (Contract.input p w)=some e ∧ ∀ z, Path x z → W n z s=some e := by
  obtain ⟨y,f,_⟩ := realize h
  rw [equal h f] at q
  have t := Report.sound (h.trans f.path) q
  refine ⟨t.1,?_⟩
  intro z a
  obtain ⟨_,g,_⟩ := realize (h.trans a)
  rw [equal (h.trans a) g]
  exact t.2 _ (f.monotone g a)

noncomputable def domain (n : Nat) (x : Tree) : Mask := fun s => (W n x s).isSome

theorem finite (h : Path (seed v p M w) x) :
    Request (domain n x) ∧ W n x []=some (Contract.input p w,none) := by
  obtain ⟨y,f,_⟩ := realize h
  unfold domain
  rw [equal h f]
  exact ⟨(Report.finite (h.trans f.path)).1,Report.rooted (h.trans f.path)⟩

theorem mono (h : Path (seed v p M w) x) (g : Path x y) :
    Includes (domain n x) (domain n y) := by
  intro s q
  obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp q
  exact Option.isSome_iff_exists.mpr ⟨_,(sound h t).2 _ g⟩

theorem graph (h : Path (seed v p M w) x) (s : Bits) (e : Label n) :
    Forest.source M s (Contract.input p w)=some e ↔ ∃ z, Path x z ∧ W n z s=some e := by
  constructor
  · intro g
    obtain ⟨_,t,k⟩ := (Report.graph h s e).mp g
    exact ⟨_,t,includes (h.trans t) k⟩
  · rintro ⟨_,t,k⟩;exact (sound (h.trans t) k).1

theorem retained (h : Path (seed v p M w) x) (s : Bits)
    (g : observe n x s=Forest.source M s (Contract.input p w)) :
    W n x s=Forest.source M s (Contract.input p w) := by
  cases t : observe n x s with
  | some e => exact (includes h t).trans (t.symm.trans g)
  | none =>
    rw [← g,t]
    cases q : W n x s with
    | none => rfl
    | some e => rw [g,(sound h q).1] at t;contradiction

theorem permanent (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) :
    Fibre.Settles (seed v p M w) (W n) (fun s => Forest.source M s (Contract.input p w)) := by
  intro k x h
  obtain ⟨y,d,g⟩ := Fibre.permanent v p M w k x h
  exact ⟨y,d,fun _ f s r => retained (h.trans (d.trans f)) s (g _ f s r)⟩

theorem cofinal {f : Nat → Tree} (p₀ : Path (seed v p M w) (f 0)) (co : Views.Cofinal f)
    (k : Nat) : ∃ j, ∀ i, j≤i → ∀ s : Bits, s.length ≤ k →
      W n (f i) s=Forest.source M s (Contract.input p w) :=
  Fibre.eventual (permanent v p M w) k p₀ co

theorem outermost (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (m : Nat) :
    ∃ k, ∀ x, Path (seed v p M w) x → ∀ j, k≤j → ∀ y, Path (Beacon.rounds x j) y →
      ∀ s : Bits, s.length≤m → W n y s=Forest.source M s (Contract.input p w) := by
  obtain ⟨k,g⟩ := Schedule.finiteDepth v p M w m
  refine ⟨k,?_⟩
  intro x h j e y f s r
  exact retained (h.trans ((Schedule.steps x (Nat.zero_le j)).trans f)) s (g x h j e y f s r)

#print axioms Relay.Focus.header
#print axioms Relay.Focus.realize
#print axioms Relay.Focus.computed
#print axioms Relay.Focus.equal
#print axioms Relay.Focus.total
#print axioms Relay.Focus.material
#print axioms Relay.Focus.includes
#print axioms Relay.Focus.sound
#print axioms Relay.Focus.finite
#print axioms Relay.Focus.mono
#print axioms Relay.Focus.graph
#print axioms Relay.Focus.permanent
#print axioms Relay.Focus.cofinal
#print axioms Relay.Focus.outermost
end Relay.Focus
