import RelayTaggedZone

/- The lower cost i counts actual marked steps. An upper step may instead
   be paid in a single copy without advancing this counter. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term Fresh Fibre
open Intact (Proper unsuffix)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {r a b c d t u y z x f g : Tree} {i j k n : Nat} {s l m q : List Tree}

theorem advance {e : Term} (h : Zone r a e) (j : H a=some c) :
    Zone r c e ∨ ∃ e', step e=some e' ∧ H (erase e)=some (erase e') ∧ Zone r c e' := by
  rcases Tagged.expose h with v|⟨t,p,u⟩
  · obtain ⟨d,f,g⟩ := exposed v j
    exact .inr ⟨d,f,by rw [← stepOK,f];rfl,g⟩
  · rw [j] at p;cases p;exact .inl u

def Wide (r a b : Tree) (i : Nat) :=
  ∃ c d l s, a=chain c l ∧ b=chain (erase d) s ∧ Zone r c d ∧ Live (erase d) ∧ Rel l s ∧
    run r i=some d

theorem Wide.first (h : Live r) (p : Rel (args a []) (args (chain r s) []))
    (e : H a=some t) : ∃ b, H (chain r s)=some b ∧ Wide r t b 1 := by
  obtain ⟨c,l,rfl,j,k⟩ := unsuffix p
  obtain ⟨f,o,_⟩ := peel ((h.up (Cone.rebuildPath j)) 1)
  rw [(Growth.delta o l).1] at e
  cases e
  obtain ⟨g,i,d⟩ := exposed (initial j) o
  have v : H r=some (erase g) := by
    change H (erase (old r))=_
    rw [← stepOK,i];rfl
  exact ⟨_,(Growth.delta v s).1,_,_,_,_,rfl,rfl,d,h.down (.more (headStep v) (.nil _)),k,i⟩

theorem Wide.expose (z : Wide r a b i) :
    Rel (args a []) (args b []) ∨ ∃ u, H a=some u ∧ Wide r u b i := by
  obtain ⟨c,d,l,s,rfl,rfl,e,h,j,run'⟩ := z
  rcases Tagged.expose e with f|⟨u,i,t⟩
  · rw [Forest.col,Forest.col,← List.nil_append l,← List.nil_append s,
        BinaryShell.argCat,BinaryShell.argCat]
    have w := Fields.rel f
    rw [columns] at w
    exact .inl (concat w j)
  · exact .inr ⟨_,(Growth.delta i l).1,_,_,_,_,rfl,rfl,t,h,j,run'⟩

theorem Wide.interval (z : Wide r a b k) (e : orbit a n=some t) :
    ∃ j d, j≤n ∧ orbit b j=some d ∧ Wide r t d (k+j) := by
  induction n generalizing t with
  | zero => cases e;exact ⟨_,_,Nat.le_refl _,rfl,z⟩
  | succ n ih =>
    rw [orbit] at e
    cases t' : orbit a n with
    | none => rw [t'] at e;contradiction
    | some w =>
      rw [t'] at e
      obtain ⟨j,d,i,o,u⟩ := ih t'
      obtain ⟨c,g,l,s,rfl,rfl,p,h,v',run'⟩ := u
      obtain ⟨f,v,_⟩ := peel ((h.up p.path) 1)
      change H (chain c l) = some t at e
      rw [(Growth.delta v l).1] at e
      cases e
      rcases advance p v with m|⟨y,d',a',m⟩
      · exact ⟨_,_,Nat.le_succ_of_le i,o,_,_,_,_,rfl,rfl,m,h,v',run'⟩
      · refine ⟨j+1,_,by omega,by rw [orbit,o]; exact (Growth.delta a' s).1,
          _,_,_,_,rfl,rfl,m,h.down (.more (headStep a') (.nil _)),v',?_⟩
        rw [Nat.add_succ,run,run']
        exact d'

#print axioms Relay.Tagged.advance
#print axioms Relay.Tagged.Wide.first
#print axioms Relay.Tagged.Wide.expose
#print axioms Relay.Tagged.Wide.interval
end Relay.Tagged
