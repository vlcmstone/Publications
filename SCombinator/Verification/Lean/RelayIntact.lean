import RelayFreshLevel

/- At the start every spine argument is a strict, intact subterm. The
   reference never grows when a free development pays for head steps. -/
namespace Relay.Intact
open Bare Bare.Tree Free Contract Fresh
set_option maxHeartbeats 1300000

inductive Proper (r : Tree) : Tree → Prop
 | first {f x} : r=app f x → Proper r f
 | second {f x} : r=app f x → Proper r x
 | left {a b} : Proper r (app a b) → Proper r a
 | right {a b} : Proper r (app a b) → Proper r b

theorem Proper.smaller {r t} (h : Proper r t) : sizeOf t < sizeOf r := by
  induction h with
  | first e | second e => subst r; simp only [Bare.Tree.app.sizeOf_spec]; omega
  | left _ ih | right _ ih => simp at ih; omega

theorem Proper.above {r t} (h : Proper r t) (x : Tree) : Proper (app r x) t := by
  induction h with
  | first e => subst r; exact (.first rfl : Proper _ _).left
  | second e => subst r; exact (.first rfl : Proper _ _).right
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right

theorem Proper.more {r t} (h : Proper r t) (l : List Tree) : Proper (chain r l) t := by
  induction l generalizing r with
  | nil => exact h
  | cons x _ ih => exact ih (h.above x)

inductive Zone (r : Tree) : Tree → Tree → Prop
 | copy {a b} : Proper r b → Path a b → Zone r a b
 | leaf : Zone r S S
 | joint {a b x y} : Zone r a b → Zone r x y → Zone r (app a x) (app b y)

inductive Fields (r : Tree) : List Tree → List Tree → Prop
 | nil : Fields r [] []
 | cons {x y l m} : Zone r x y → Fields r l m → Fields r (x::l) (y::m)

variable {r a b c a' b' x y : Tree} {l m : List Tree}

theorem Zone.path (h : Zone r a b) : Path a b := by
  induction h with
  | copy _ p => exact p
  | leaf => exact .nil _
  | joint _ _ i j => exact i.pair j

theorem Fields.lift (t : Fields r l m) (p : Zone r a b) :
    Zone r (chain a l) (chain b m) := by
  induction t generalizing a b with
  | nil => exact p
  | cons f _ ih => exact ih (p.joint f)

theorem Fields.last (t : Fields r l m) (p : Zone r a b) :
    Fields r (l++[a]) (m++[b]) := by
  induction t with
  | nil => exact .cons p .nil
  | cons f _ ih => exact .cons f ih

theorem below (h : Proper r b) (p : ∀ t ∈ m, Proper r t) :
    ∀ t ∈ args b m, Proper r t := by
  induction b generalizing m with
  | S => exact p
  | app f z ih _ =>
    apply ih h.left
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact h.right
    · exact p _ e

theorem splitFields (k : Rel l m) (h : ∀ t ∈ m, Proper r t) : Fields r l m := by
  induction k with
  | nil => exact .nil
  | cons f _ ih =>
    exact .cons (.copy (h _ (by simp)) f) (ih (fun t p => h t (List.mem_cons_of_mem _ p)))

theorem initial (k : Rel (args a []) (args b [])) :
    Fields b (args a []) (args b []) :=
  splitFields k (by
    cases b with
    | S => simp [args]
    | app f t =>
      exact below (b:=f) (m:=[t]) (.first rfl) (by
        intro u hu
        obtain rfl : u=t := List.mem_singleton.mp hu
        exact .second rfl))

def Column (r a b : Tree) := Fields r (args a []) (args b [])
theorem Column.zone (k : Column r a b) : Zone r a b := by
  have t := Fields.lift k (.leaf (r:=r))
  have g (t : Tree) : chain S (args t []) = t := Contract.build t []
  rwa [g,g] at t

theorem Column.extend (k : Column r a b) (p : Zone r x y) :
    Column r (app a x) (app b y) := by
  have f (t z : Tree) : args (app t z) [] = args t [] ++ [z] := by
    change args t ([]++[z]) = _
    exact BinaryShell.argCat t [] [z]
  unfold Column
  rw [f,f]
  exact Fields.last k p

/-- Only zones can pay for a head step. Otherwise split them as far as
    necessary to expose the full column of both terms. -/
theorem expose (z : Zone r a b) :
    Column r a b ∨ ∃ u, H a = some u ∧ Zone r u b := by
  induction z with
  | copy h p =>
    rcases Cone.splitPath p with k|⟨u,e,g⟩
    · exact .inl (splitFields k (below h (by simp)))
    · exact .inr ⟨u,e,.copy h g⟩
  | leaf => exact .inl Fields.nil
  | @joint f g x y _ q ih _ =>
    rcases ih with k|⟨u,e,g⟩
    · exact .inl (k.extend q)
    · exact .inr ⟨app u x,(Growth.delta e [x]).1,g.joint q⟩

/-- An exposed step copies the third zone twice, without identifying future
    reductions of the two occurrences. The three constructors are common. -/
theorem exposed (k : Column r a b) (e : H a = some c) :
    ∃ d, H b = some d ∧ Zone r c d := by
  unfold Column at k
  unfold H at *
  generalize args a [] = s at *
  generalize args b [] = t at *
  cases k with
  | nil => contradiction
  | cons f k =>
    cases k with
    | nil => contradiction
    | cons g k =>
      cases k with
      | nil => contradiction
      | cons x q =>
        cases e
        exact ⟨_,rfl,q.lift ((f.joint x).joint (g.joint x))⟩

theorem step (z : Zone r a b) (e : H a = some c) :
    Zone r c b ∨ ∃ d, H b = some d ∧ Zone r c d := by
  rcases expose z with k|⟨u,h,g⟩
  · exact .inr (exposed k e)
  · rw [e] at h; cases h; exact .inl g

theorem interval {n : Nat} (z : Zone r a b) (e : orbit a n = some c) :
    ∃ j d, j ≤ n ∧ orbit b j = some d ∧ Zone r c d := by
  induction n generalizing c with
  | zero => simp [orbit] at e; subst c; exact ⟨0,b,Nat.le_refl _,rfl,z⟩
  | succ n ih =>
    rw [orbit] at e
    cases t : orbit a n with
    | none => rw [t] at e; contradiction
    | some u =>
      rw [t] at e
      obtain ⟨j,d,h,k,g⟩ := ih t
      rcases step g e with p|⟨w,f,p⟩
      · exact ⟨j,d,by omega,k,p⟩
      · exact ⟨j+1,w,by omega,by rw [orbit,k];exact f,p⟩


theorem Fields.rel (h : Fields r l m) : Rel l m := by
  induction h with
  | nil => exact .nil
  | cons t _ ih => exact .cons t.path ih

def Piece (r t : Tree) (l : List Tree) (b : Tree) :=
  ∃ w s k m, l=k++m ∧ b=chain w s ∧ Proper r w ∧ Path (chain t k) w ∧ Rel m s

theorem strip {f x} (z : Zone r (chain (app f x) l) b) :
    Develop (app f x,l) b ∨ Piece r (app f x) l b := by
  obtain ⟨l,rfl⟩ : ∃ t : List Tree, l=t.reverse := ⟨l.reverse,by simp⟩
  induction l generalizing b with
  | nil =>
    change Zone r (app f x) b at z
    cases z with
    | copy p h => exact .inr ⟨_,[],[],[],rfl,rfl,p,h,.nil⟩
    | joint p h => exact .inl ⟨_,[],rfl,.keep p.path h.path,.nil⟩
  | cons t l ih =>
    rw [List.reverse_cons,← Growth.cat] at z
    rw [List.reverse_cons]
    change Zone r (app (chain (app f x) l.reverse) t) b at z
    cases z with
    | copy p h =>
      exact .inr ⟨_,[],_,[],List.append_nil _ |>.symm,rfl,p,by rw [← Growth.cat];exact h,.nil⟩
    | @joint _ _ _ y p h =>
      rcases ih p with ⟨a,s,rfl,g,d⟩|⟨w,s,k,m,e,rfl,g,d,v⟩
      · exact .inl ⟨a,s++[y],by rw [← Growth.cat];rfl,g,Fresh.append d h.path⟩
      · exact .inr ⟨w,s++[y],k,m++[t],by rw [e,List.append_assoc],
          by rw [← Growth.cat];rfl,g,d,Fresh.append v h.path⟩

#print axioms Relay.Intact.Proper.smaller
#print axioms Relay.Intact.Proper.more
#print axioms Relay.Intact.initial
#print axioms Relay.Intact.exposed
#print axioms Relay.Intact.interval
#print axioms Relay.Intact.Fields.rel
#print axioms Relay.Intact.strip
end Relay.Intact
