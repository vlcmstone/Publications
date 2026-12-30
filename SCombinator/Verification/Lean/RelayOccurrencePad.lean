import RelayOccurrenceBranch
import RelayFreshExtra

/- Comparison of the two left prefixes at an arbitrary restart. The
   fields of the boot shell stay outside the active computation. -/
/- Specialization of RelayRadiusPad to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Bare Bare.Tree Free Contract
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms)
open Fresh (Level atLevel Develop Rim Cut)
open Early (Clear Opened Mount Seek Good)
open Tagged (Restart)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids js : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r s : List Tree} {P : Tree → Prop}

open Service (extra)
variable {j : Tree} {o : Bits}

theorem compare (e : chain x r=chain a s) :
    (∃ t, x=chain a t) ∨ ∃ t, a=chain x t := by
  obtain ⟨r,rfl⟩ : ∃ t : List Tree, r=t.reverse := ⟨r.reverse,by simp⟩
  induction r generalizing s with
  | nil => exact .inl ⟨_,e⟩
  | cons h r ih =>
    rcases Intact.emptyOrLast s with rfl|⟨t,f,rfl⟩
    · exact .inr ⟨_,e.symm⟩
    · rw [List.reverse_cons,← Growth.cat,← Growth.cat] at e
      exact ih (Tree.app.inj e).1

theorem enlarge (e : Restart x) (t : List Tree) : Restart (chain x t) :=
  Tagged.enlarge e t

theorem Barrier.pad (h : Barrier x) (g : Markers.safe (chain j (extra v o w)))
    (f : Rel (extra v o w) l) : Barrier (chain x l) := by
  obtain ⟨_,d,t⟩ := h
  exact ⟨_,Free.under d (same l),by rw [Fibre.skipBoot _ _ _ g f];exact t⟩

theorem Surprise.trim (h : Surprise (chain x l)) (g : Markers.safe (chain j (extra v o w)))
    (f : Rel (extra v o w) l) (v' : Live x) : Surprise x := by
  obtain ⟨a,b,y,p,i,d,e⟩ := h
  obtain ⟨z,s,rfl,u,k⟩ := Fibre.separate v' p
  rw [Fibre.skipBoot _ _ _ g f] at a
  rw [Fibre.skipBoot _ _ _ g (Cone.compose f k)] at e
  exact ⟨a,fun h => b (h.pad g f),z,u,i,d,e⟩

theorem Region.pad (h : Region P x) (g : Markers.safe (chain j (extra v o w))) :
    Region P (chain x (extra v o w)) := by
  refine ⟨h.live.extra _,?_,?_⟩
  · intro a s e i k
    obtain ⟨z,l,eq,m,f⟩ := Fibre.separate h.live e
    rw [eq] at k
    have d := k.trim g f (h.live.down m)
    rcases compare eq.symm with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact h.descent _ _ m i d
    · exact enlarge (h.descent z [] m (h.live.down m) d) t
  · intro y p a b d
    obtain ⟨_,_,rfl,u,f⟩ := Fibre.separate h.live p
    rw [Fibre.skipBoot _ _ _ g f] at d
    exact h.branches _ u a b d

theorem Stage.pad (h : Stage P t) (g : Markers.safe (chain j (extra v o w))) :
    Stage P (t.1,t.2++extra v o w) := by
  refine ⟨h.active,?_,?_⟩
  · rintro x ⟨b,r,rfl,k,d⟩
    obtain ⟨l,s,rfl,f,e⟩ := SignalPath.strip (r:=t.2) (l:=extra v o w) d
    rw [← Growth.cat]
    exact (h.closed _ ⟨b,l,rfl,k,f⟩).pad g e
  · unfold atLevel
    rw [← Growth.cat]
    exact h.region.pad g

#print axioms Relay.Occurrence.compare
#print axioms Relay.Occurrence.enlarge
#print axioms Relay.Occurrence.Surprise.trim
#print axioms Relay.Occurrence.Region.pad
#print axioms Relay.Occurrence.Stage.pad
end Relay.Occurrence
