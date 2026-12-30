import RelayTaggedWide

/- The operational anchor is the exact old prefix before all leading
   fresh applications. Its identity comes from the trace, never a search
   for a syntactically equal subtree. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term Fresh Fibre
open Intact (Proper emptyOrLast unlast)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {r a b c d t u y z x f g : Tree} {i j k n : Nat} {s l m q : List Tree}

def Returned (r : Tree) (i : Nat) :=
  ∃ e, run r i=some e ∧ Proper r (anchor e) ∧ Live (anchor e)

theorem strip {e : Term} (v : Live (app f x)) (z : Zone r (chain (app f x) l) e) :
    Develop (app f x,l) (erase e) ∨ (Proper r (anchor e) ∧ Live (anchor e)) := by
  obtain ⟨l,rfl⟩ : ∃ t : List Tree, l=t.reverse := ⟨l.reverse,by simp⟩
  induction l generalizing e with
  | nil =>
    change Zone r (app f x) e at z
    cases z with
    | copy p h => exact .inr ⟨p,v.down h⟩
    | joint p h => exact .inl ⟨_,[],rfl,.keep p.path h.path,.nil⟩
  | cons t l ih =>
    rw [List.reverse_cons,← Growth.cat] at z
    rw [List.reverse_cons]
    change Zone r (app (chain (app f x) l.reverse) t) e at z
    cases z with
    | copy p h =>
      have k := v.extra (l.reverse++[t])
      rw [← Growth.cat] at k
      exact .inr ⟨p,k.down h⟩
    | @joint _ _ _ y p h =>
      rcases ih p with ⟨a,s,e',g,d'⟩|u
      · exact .inl ⟨a,s++[erase y],by rw [← Growth.cat,erase,e'];rfl,g,Fresh.append d' h.path⟩
      · exact .inr u

theorem Wide.strip (v : Live (app f x)) (z : Wide r (chain (app f x) l) b i) :
    Develop (app f x,l) b ∨ Returned r i := by
  obtain ⟨l,rfl⟩ : ∃ t : List Tree, l=t.reverse := ⟨l.reverse,by simp⟩
  induction l generalizing b with
  | nil =>
    obtain ⟨c,d,m,q,e,rfl,p,h,k,run'⟩ := z
    rcases emptyOrLast m with rfl|⟨s,t,rfl⟩
    · cases k
      change app f x=c at e
      subst c
      rcases Tagged.strip (l:=[]) v p with w|w
      · exact .inl w
      · exact .inr ⟨d,run',w⟩
    · obtain ⟨u,y,rfl,j,a⟩ := unlast k
      rw [← Growth.cat] at e ⊢
      change app f x = app (chain c s) t at e
      cases e
      exact .inl ⟨_,[],rfl,.keep (Free.under p.path j) a,.nil⟩
  | cons t l ih =>
    rw [List.reverse_cons] at z ⊢
    obtain ⟨c,d,m,q,e,rfl,p,h,k,run'⟩ := z
    rcases emptyOrLast m with rfl|⟨s,a,rfl⟩
    · cases k
      change _=c at e
      subst c
      rcases Tagged.strip v p with w|w
      · exact .inl w
      · exact .inr ⟨d,run',w⟩
    · obtain ⟨u,y,rfl,j,h'⟩ := unlast k
      rw [← Growth.cat,← Growth.cat] at e
      rw [← Growth.cat]
      obtain ⟨ec,rfl⟩ := Tree.app.inj e
      rcases ih (b:=chain (erase d) u) ⟨c,d,s,u,ec,rfl,p,h,j,run'⟩ with ⟨a',s',v,g,d'⟩|w
      · exact .inl ⟨a',s'++[y],by rw [← Growth.cat];exact congrArg (fun t => app t y) v,
          g,Fresh.append d' h'⟩
      · exact .inr w

#print axioms Relay.Tagged.strip
#print axioms Relay.Tagged.Wide.strip
end Relay.Tagged
