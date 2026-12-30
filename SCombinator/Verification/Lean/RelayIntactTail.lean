import RelayIntact
import RelayShelter

/- The exterior list belongs to the surrounding context. Only an
   intact subterm of the productive prefix is a valid new start. -/
namespace Relay.Intact
open Bare Bare.Tree Free Contract Fresh Fibre
set_option maxHeartbeats 1550000
set_option maxRecDepth 8192
variable {r a b c d t u y z x f g : Tree} {i j k n : Nat} {s l m q : List Tree}

theorem uncat {o : List Tree} (p : Rel o (l++s)) :
    ∃ k m, o=k++m ∧ Rel k l ∧ Rel m s := by
  induction l generalizing o with
  | nil => exact ⟨[],_,rfl,.nil,p⟩
  | cons a l ih =>
    cases p with
    | cons h j =>
      obtain ⟨_,_,rfl,k,d⟩ := ih j
      exact ⟨_::_,_,rfl,.cons h k,d⟩

theorem unsuffix (p : Rel (args a []) (args (chain r s) [])) :
    ∃ c l, a=chain c l ∧ Rel (args c []) (args r []) ∧ Rel l s := by
  rw [Forest.col,← List.nil_append s,BinaryShell.argCat] at p
  obtain ⟨t,l,h,k,d⟩ := uncat p
  have b : chain S (args a [])=a := Contract.build a []
  rw [h,← Growth.cat] at b
  refine ⟨_,_,b.symm,?_,d⟩
  rw [argsChain,List.append_nil]
  exact k

def Wide (r a b : Tree) :=
  ∃ c d l s, a=chain c l ∧ b=chain d s ∧ Zone r c d ∧ Live d ∧ Rel l s

theorem Wide.first (h : Live r) (p : Rel (args a []) (args (chain r s) []))
    (e : H a=some t) : ∃ b, H (chain r s)=some b ∧ Wide r t b := by
  obtain ⟨c,l,rfl,j,k⟩ := unsuffix p
  obtain ⟨f,o,_⟩ := peel ((h.up (Cone.rebuildPath j)) 1)
  rw [(Growth.delta o l).1] at e
  cases e
  obtain ⟨g,i,d⟩ := exposed (initial j) o
  exact ⟨_,(Growth.delta i s).1,_,_,_,_,rfl,rfl,d,h.down (.more (headStep i) (.nil _)),k⟩

theorem Wide.expose (z : Wide r a b) :
    Rel (args a []) (args b []) ∨ ∃ u, H a=some u ∧ Wide r u b := by
  obtain ⟨c,d,l,s,rfl,rfl,e,h,j⟩ := z
  rcases Intact.expose e with f|⟨u,i,t⟩
  · rw [Forest.col,Forest.col,← List.nil_append l,← List.nil_append s,
        BinaryShell.argCat,BinaryShell.argCat]
    exact .inl (concat (Fields.rel f) j)
  · exact .inr ⟨_,(Growth.delta i l).1,_,_,_,_,rfl,rfl,t,h,j⟩

theorem Wide.interval (z : Wide r a b) (e : orbit a n=some t) :
    ∃ j d, j≤n ∧ orbit b j=some d ∧ Wide r t d := by
  induction n generalizing t with
  | zero => cases e; exact ⟨0,_,by omega,rfl,z⟩
  | succ n ih =>
    rw [orbit] at e
    cases t' : orbit a n with
    | none => rw [t'] at e;contradiction
    | some w =>
      rw [t'] at e
      obtain ⟨j,d,i,o,u⟩ := ih t'
      obtain ⟨c,g,l,s,rfl,rfl,p,h,k⟩ := u
      obtain ⟨f,v,_⟩ := peel ((h.up p.path) 1)
      change H (chain c l) = some t at e
      rw [(Growth.delta v l).1] at e
      cases e
      rcases Intact.step p v with m|⟨y,d',m⟩
      · exact ⟨_,_,by exact Nat.le_succ_of_le i,o,_,_,_,_,rfl,rfl,m,h,k⟩
      · exact ⟨j+1,_,by omega,by rw [orbit,o]; exact (Growth.delta d' s).1,
          _,_,_,_,rfl,rfl,m,h.down (.more (headStep d') (.nil _)),k⟩

theorem unlast (p : Rel (l++[t]) s) :
    ∃ m y, s=m++[y] ∧ Rel l m ∧ Path t y := by
  obtain ⟨m,y,rfl,j,d⟩ := SignalPath.strip p
  cases d with
  | cons g k => cases k;exact ⟨_,_,rfl,j,g⟩

theorem emptyOrLast (s : List Tree) : s=[] ∨ ∃ m t, s=m++[t] := by
  have h : s=s.reverse.reverse := by simp
  cases d : s.reverse with
  | nil => rw [d] at h; exact .inl h
  | cons t m => rw [d,List.reverse_cons] at h; exact .inr ⟨_,_,h⟩

theorem Wide.strip (z : Wide r (chain (app f x) l) b) :
    Develop (app f x,l) b ∨ Piece r (app f x) l b := by
  obtain ⟨l,rfl⟩ : ∃ t : List Tree, l=t.reverse := ⟨l.reverse,by simp⟩
  induction l generalizing b with
  | nil =>
    obtain ⟨c,d,m,q,e,rfl,p,h,k⟩ := z
    rcases emptyOrLast m with rfl|⟨s,t,rfl⟩
    · cases k
      change app f x=c at e
      subst c
      exact Intact.strip (l:=[]) p
    · obtain ⟨u,y,rfl,j,i⟩ := unlast k
      rw [← Growth.cat] at e ⊢
      change app f x = app (chain c s) t at e
      cases e
      exact .inl ⟨_,[],rfl,.keep (Free.under p.path j) i,.nil⟩
  | cons t l ih =>
    rw [List.reverse_cons] at z ⊢
    obtain ⟨c,d,m,q,e,rfl,p,h,k⟩ := z
    rcases emptyOrLast m with rfl|⟨s,a,rfl⟩
    · cases k
      change _=c at e
      subst c
      exact Intact.strip p
    · obtain ⟨u,y,rfl,j,i⟩ := unlast k
      rw [← Growth.cat,← Growth.cat] at e
      rw [← Growth.cat]
      change app (chain (app f x) l.reverse) t = app (chain c s) a at e
      obtain ⟨ec,rfl⟩ := Tree.app.inj e
      rcases ih (b:=chain d u) ⟨c,d,s,u,ec,rfl,p,h,j⟩ with
        ⟨a',s',v,g,d'⟩|⟨w,s',k',m',w',v,g,d',q'⟩
      · exact .inl ⟨a',s'++[y],by rw [← Growth.cat];exact congrArg (fun t => app t y) v,
          g,Fresh.append d' i⟩
      · exact .inr ⟨w,s'++[y],k',m'++[t],by rw [w',List.append_assoc],
          by rw [← Growth.cat];exact congrArg (fun t => app t y) v,g,d',Fresh.append q' i⟩

#print axioms Relay.Intact.unsuffix
#print axioms Relay.Intact.Wide.first
#print axioms Relay.Intact.Wide.expose
#print axioms Relay.Intact.Wide.interval
#print axioms Relay.Intact.Wide.strip
end Relay.Intact
