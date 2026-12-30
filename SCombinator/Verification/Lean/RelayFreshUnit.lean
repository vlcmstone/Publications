import RelayFreshSide

/- Extend the trie at a prescribed missing child. Each ancestor
   retains its own answer. Every other query has its initial value. -/
namespace Relay.Fresh
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms spot)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r : List Tree}
open Early (Clear Later Mount Promise Patch Seek Child)
open Look (walk Label terminal)
variable {s : Bits} {j : Bool} {c' : Tape.Cfg n}

def Gain (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits)
    (c : Tape.Cfg n) (x : Tree) (s : Bits) :=
  ∃ z e, Path x z ∧ Fixed v p M u z ∧ walk p s c z=some e ∧
     ∀ t, t≠s → walk p t c x=walk p t c z

theorem Gain.before (g : Gain v p M u c y s) (h : Path x y)
    (a : ∀ t, walk p t c x=walk p t c y) : Gain v p M u c x s := by
  obtain ⟨_,_,p,f,k,j⟩ := g
  exact ⟨_,_,h.trans p,f,k,fun t r => (a t).trans (j _ r)⟩

theorem Pair.lift (g : Pair v p M u c x a b r)
    (e : ∃ y k, Path (bif j then b else a) y ∧ Fixed v p M u y ∧ side p c y s=some k ∧
      ∀ t, t≠s → side p c (bif j then b else a) t=side p c y t) :
    Gain v p M u c x (j::s) := by
  obtain ⟨y,k,f,d,w,t⟩ := e
  obtain ⟨z,h,q,i,u⟩ := g.replace (i:=j) f d
  refine ⟨z,k,h,q,(i _).trans w,?_⟩
  rintro (_|⟨b,v⟩) m
  · rfl
  · by_cases eq : b=j
    · subst b
      rw [atSide g.1,i]
      exact t _ (fun e => m (by rw [e]))
    · exact u b eq v

theorem extend (law : Laws v) (q : Fixed v p M u x) (g : Guide v p M u c x)
    (parent : walk p s c x=some (c',none)) (off : walk p (s++[i]) c x=none) :
    Gain v p M u c x (s++[i]) := by
  induction s generalizing x c with
  | nil =>
    obtain ⟨y,a,b,r,h,d,t⟩ := arrange law g q
    apply Gain.before _ h d
    change walk p [i] c x=none at off
    rw [d,atSide t.1] at off
    obtain ⟨w,f⟩ := t.pick i
    exact t.lift (j:=i) (s:=[]) (addHere law w f off)
  | cons j s ih =>
    obtain ⟨y,a,b,r,h,d,t⟩ := arrange law g q
    apply Gain.before _ h d
    rw [d,atSide t.1] at parent
    change walk p (j::(s++[i])) c x=none at off
    rw [d,atSide t.1] at off
    obtain ⟨w,f⟩ := t.pick j
    generalize e : (bif j then b else a)=k at parent off w f
    cases z : spot p c k with
    | none => simp [side,z] at parent
    | some m =>
      cases m with
      | inl o =>
        cases s <;> simp [side,z,terminal] at parent
      | inr b' =>
        simp only [side,z] at parent off
        obtain ⟨v',p'⟩ := w.edit law z
        obtain ⟨l,d,m,n,a',w'⟩ := ih f v' parent off
        have j' := p' l m
        apply t.lift (j:=j) (s:=s++[i])
        rw [e]
        refine ⟨l,d,m,n,?_,?_⟩
        · simpa only [side,j'] using a'
        · intro s g
          simp only [side,z,j']
          exact w' s g

#print axioms Relay.Fresh.Gain.before
#print axioms Relay.Fresh.Pair.lift
#print axioms Relay.Fresh.extend
end Relay.Fresh
