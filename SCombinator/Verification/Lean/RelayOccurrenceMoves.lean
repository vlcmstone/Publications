import RelayTaggedWindow

/- An interval may be concatenated with another at the same physical
   boundary. A common development is transported by the second interval,
   whereas a restart in the original prefix is already sufficient. -/
/- Specialization of RelayRadiusMoves to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Bare Bare.Tree Free Contract
open Fresh (Level atLevel Develop Rim Keeps concrete concat)
open Fibre (Live)
open Tagged (Restart Window Across)
open Veil (Steps)
open Debris (Silent Params)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {v : Env} {x y z a b : Tree} {n m : Nat} {q : Rule}
variable {l r s u : List Tree} {P Q T : Level}

def Lift (P Q : Level) :=
  ∀ a, Develop P a → ∃ b, Path a b ∧ Develop Q b

structure Bound (P Q : Level) : Prop where
  up : Live Q.1 → Live P.1
  window : Window (atLevel P) Q.1 Q.2

theorem Bound.join (h : Bound P Q) (g : Bound Q T) (k : Lift Q T) : Bound P T := by
  refine ⟨fun v => h.up (g.up v),?_⟩
  intro v r s i d
  rcases h.window (g.up v) r s i d with j|⟨b,p,e⟩|u
  · exact g.window v _ _ i j
  · obtain ⟨_,f,z⟩ := k b e
    exact .inr (.inl ⟨_,p.trans f,z⟩)
  · exact .inr (.inr u)

theorem lift (k : Keeps x y l) (s : List Tree) : Lift (x,s) (y,l++s) := by
  rintro a ⟨b,t,rfl,e,p⟩
  obtain ⟨_,u,f,k,j⟩ := k b e
  exact ⟨_,Free.under f (same t),_,u++t,Growth.cat _ _ _,k,concat j p⟩

theorem bound (k : Across x y l) (d : Steps n x (chain y l)) (s : List Tree) :
    Bound (x,s) (y,l++s) :=
  ⟨fun h => (h.extra l).up (Free.path (concrete d)), k s⟩

def Moves (n : Nat) (x y : Tree) :=
  ∃ l, Silent l ∧ Steps n x (chain y l) ∧ Keeps x y l ∧ Across x y l
def Runs (x y : Tree) := ∃ n, Moves n x y

theorem certified (h : RuleValid q) (c : clean q.input=q.input) (w : q.watch=.call)
    (d : Debris.verify q=true) (p : Params v) (k : Veil.audit q=true)
    (b : Intact.Within q) : Moves q.steps (erase v q.input) (erase v q.output) := by
  obtain ⟨l,s,u,g⟩ := Fresh.certified h c w d p k
  exact ⟨l,s,u,g,Tagged.across (concrete u) (b v l (concrete u))⟩

theorem Moves.thenDo (h : Moves n x y) (g : Moves m y z) : Moves (n+m) x z := by
  obtain ⟨l,c,t,i,k⟩ := h
  obtain ⟨r,d,u,j,w⟩ := g
  refine ⟨r++l,fun f e => (List.mem_append.mp e).elim (d f) (c f),
    by rw [← Growth.cat];exact t.trans (u.extra l),i.trans j,fun s => ?_⟩
  rw [List.append_assoc]
  exact ((bound k t s).join (bound w u (l++s)) (lift j (l++s))).window

theorem Moves.veil (h : Moves n x y) : Veil.Moves n x y := by
  obtain ⟨l,c,t,_⟩ := h
  exact ⟨l,c,t⟩

theorem Runs.refl (x : Tree) : Runs x x :=
  ⟨0,[],by simp [Silent],.nil _,(fun a h => ⟨a,[],.nil _,h,.nil⟩),fun _ _ _ _ _ d => .inl d⟩

theorem Runs.trans (h : Runs x y) (g : Runs y z) : Runs x z := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := g
  exact ⟨_,i.thenDo j⟩

#print axioms Relay.Occurrence.Bound.join
#print axioms Relay.Occurrence.lift
#print axioms Relay.Occurrence.bound
#print axioms Relay.Occurrence.certified
#print axioms Relay.Occurrence.Moves.thenDo
#print axioms Relay.Occurrence.Moves.veil
#print axioms Relay.Occurrence.Runs.trans
end Relay.Occurrence
