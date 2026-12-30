import RelayIntactTail

/- The exterior list belongs to the surrounding context. Only an
   intact subterm of the productive prefix is a valid new start. -/
namespace Relay.Intact
open Bare Bare.Tree Free Contract Fresh Fibre
set_option maxHeartbeats 1550000
set_option maxRecDepth 8192
variable {r a b c d t u y z x f g : Tree} {i j k n : Nat} {s l m q : List Tree}

theorem more (e : orbit a n=some b) (s : List Tree) :
    orbit (chain a s) n=some (chain b s) := by
  induction n generalizing b with
  | zero => cases e; rfl
  | succ n ih =>
    rw [orbit] at e ⊢
    cases t : orbit a n with
    | none => rw [t] at e;contradiction
    | some u =>
      rw [t] at e
      rw [ih t]
      exact (Growth.delta e s).1

theorem addition (e : orbit a i=some b) (j : Nat) :
    orbit a (i+j)=orbit b j := by
  induction j with
  | zero => exact e
  | succ j ih => rw [Nat.add_succ,orbit,ih];rfl

theorem Proper.base (h : Proper r (chain d s)) : Proper r d := by
  induction s generalizing d with
  | nil => exact h
  | cons _ _ ih => exact (ih h).left

theorem trim (e : chain d s=chain t l) (h : Proper r t) (v : Live t) (p : Live d) :
    ∃ b m, d=chain b m ∧ Proper r b ∧ Live b := by
  obtain ⟨l,rfl⟩ : ∃ t : List Tree, l=t.reverse := ⟨l.reverse,by simp⟩
  induction l generalizing s with
  | nil =>
    change _=t at e
    subst t
    exact ⟨_,[],rfl,h.base,p⟩
  | cons a l ih =>
    rcases emptyOrLast s with rfl|⟨q,y,rfl⟩
    · exact ⟨_,_,e,h,v⟩
    · rw [List.reverse_cons,← Growth.cat,← Growth.cat] at e
      exact ih (Tree.app.inj e).1

def Reset (r : Tree) :=
  ∃ k w s, 0<k ∧ k≤19 ∧ orbit r k=some (chain w s) ∧ Proper r w ∧ Live w

def Common (a y : Tree) (l : List Tree) :=
  ∃ b, Path a b ∧ Develop (y,l) b

def Outcome (r : Tree) (s : List Tree) (y : Tree) (l : List Tree) :=
  Common (chain r s) y l ∨ Reset r

def Window (x y : Tree) (l : List Tree) :=
  Live y → ∀ r s, Live r → Path x (chain r s) →
    Path (chain y l) (chain r s) ∨ Outcome r s y l

theorem finish (h : Live r) (v : Live y) (e : orbit (chain r s) i=some b)
    (u : Wide r (chain y l) b) (p : 0<i) (q : i≤19) :
    Outcome r s y l := by
  cases y with
  | S => have g := v.wide;cases g
  | app f x =>
    rcases u.strip with g|⟨w,m,t,_,_,rfl,k,j,_⟩
    · exact .inl ⟨_,Free.path e,g⟩
    · obtain ⟨d,a⟩ := h i
      have t' := Option.some.inj ((more a s).symm.trans e)
      obtain ⟨b,l',rfl,g,z⟩ := trim t' k ((v.extra t).down j) (h.down (Free.path a))
      exact .inr ⟨i,b,l',p,q,a,g,z⟩

theorem segment (h : Live r) (v : Live y) (e : orbit a (n+1)=some (chain y l))
    (p : Rel (args a []) (args (chain r s) [])) (q : n+1≤19) :
    Outcome r s y l := by
  have up := ((h.extra s).up (Cone.rebuildPath p))
  obtain ⟨t,h',_⟩ := peel (up 1)
  obtain ⟨b,j,z⟩ := Wide.first h p h'
  rw [Free.shift h'] at e
  obtain ⟨i,d,k,f,g⟩ := z.interval e
  exact finish (i:=i+1) h v (by rw [Free.shift j];exact f) g (by omega) (by omega)

theorem short (e : orbit x n=some (chain y l)) (q : n≤19) : Window x y l := by
  intro v r s h p
  induction n generalizing x with
  | zero => cases e; exact .inl p
  | succ n ih =>
    rcases Cone.splitPath p with u|⟨_,f,g⟩
    · exact .inr (segment h v e u q)
    · rw [Free.shift f] at e
      exact ih e (by omega) g

#print axioms Relay.Intact.more
#print axioms Relay.Intact.addition
#print axioms Relay.Intact.trim
#print axioms Relay.Intact.finish
#print axioms Relay.Intact.segment
#print axioms Relay.Intact.short
end Relay.Intact
