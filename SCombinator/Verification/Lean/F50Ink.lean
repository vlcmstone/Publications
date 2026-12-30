import F50Backwards
import F50Cube

/- A2. A simultaneous intervention is indexed by a single Boolean mask.
   The same mask is used on both copies of a duplicated argument. -/
namespace Fixed50.Residue
open Bare Bare.Tree Relay Free
open Relay.Markers (note)
open Relay.Look (arms)
open Relay.Early (Seek Clear Good)
open LeftmostH (ar)
open Fixed50.Cube (Mask)
open Fixed50.Backwards (Kept)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Anchor (t : Tree) :=
  ∃ x y z, t=app (app x y) z ∧ 3≤ar x ∧ note z=some 8

/-- At input P is False, with NoDup required on the whole list.
    During transport only the colors below anchors need be distinct. -/
inductive Paint (P : Tree → Prop) : Tree → (Mask → Tree) → List Nat → Prop where
  | leaf : Paint P S (fun _ => S) []
  | fork {x y : Tree} {f g : Mask → Tree} {d e : List Nat} :
      Paint P x f d → Paint P y g e → (P (app x y) → (d++e).Nodup) →
      Paint P (app x y) (fun b => app (f b) (g b)) (d++e)
  | coin (j : Nat) (f g x : Tree) :
      Paint P (app (app (app S f) g) x)
        (fun b => if b j then app (app f x) (app g x) else app (app (app S f) g) x) [j]

abbrev Unrestricted := Paint (fun _ => False)
abbrev Ink := Paint Anchor
variable {P : Tree → Prop} {x y u v z w a b t : Tree} {d e : List Nat}
  {f g : Mask → Tree} {m : Mask}

theorem empty (t : Tree) : Ink t (fun _ => t) [] := by
  induction t with
  | S => exact .leaf
  | app a b i j => exact .fork i j (by simp)

theorem start (p : Unrestricted x f d) (h : d.Nodup) : Ink x f d := by
  induction p with
  | leaf => exact .leaf
  | coin => exact .coin _ _ _ _
  | fork _ _ _ i j =>
    have u := List.nodup_append.mp h
    exact .fork (i u.1) (j u.2.1) (fun _ => h)

theorem Paint.path (p : Paint P x f d) (m : Mask) : Path x (f m) := by
  induction p with
  | leaf => exact .nil _
  | fork _ _ _ i j => exact i.pair j
  | coin j =>
    dsimp only
    split
    · exact .more (.here _ _ _) (.nil _)
    · exact .nil _

theorem Paint.quiet (p : Paint P x f d) (h : ∀ i ∈ d, m i=false) : f m=x := by
  induction p with
  | leaf => rfl
  | fork _ _ _ i j =>
    exact congrArg₂ app (i fun _ k => h _ (List.mem_append.mpr (.inl k)))
      (j fun _ k => h _ (List.mem_append.mpr (.inr k)))
  | coin j => simp [h j (by simp)]

theorem Paint.only (p : Paint P x f d) {m n : Mask} (h : ∀ i ∈ d, m i=n i) : f m=f n := by
  induction p with
  | leaf => rfl
  | fork _ _ _ i j =>
    exact congrArg₂ app (i fun _ k => h _ (List.mem_append.mpr (.inl k)))
      (j fun _ k => h _ (List.mem_append.mpr (.inr k)))
  | coin j => simp [h j (by simp)]

theorem Paint.more (p : Paint P x f d) {m n : Mask} (h : Cube.Incl d m n) :
    Path (f m) (f n) := by
  induction p with
  | leaf => exact .nil _
  | fork _ _ _ i j =>
    exact (i (Cube.inclBoth.mp h).1).pair (j (Cube.inclBoth.mp h).2)
  | coin j =>
    cases k : m j with
    | true => simp only [k,h j (by simp) k,ite_true]; exact .nil _
    | false =>
      cases b : n j <;> simp only [k,b,Bool.false_eq_true,ite_false,ite_true]
      · exact .nil _
      · exact .more (.here _ _ _) (.nil _)

def Mirror (x : Tree) (f g : Mask → Tree) :=
  ∀ m, f m=g m ∨ (Rel (args x []) (args (f m) []) ∧ H (f m)=some (g m))

theorem extend (k : Rel (args x []) (args y [])) (p : Path a b) :
    Rel (args (app x a) []) (args (app y b) []) := by
  have add {l r : List Tree} (v : Rel l r) : Rel (l++[a]) (r++[b]) := by
    induction v with
    | nil => exact .cons p .nil
    | cons j _ ih => exact .cons j ih
  change Rel (args x ([]++[a])) (args y ([]++[b]))
  rw [BinaryShell.argCat,BinaryShell.argCat]
  exact add k

theorem high (h : Clean.Head x y) : 3≤ar x := by
  induction h with
  | fire => exact Nat.le_refl _
  | left _ _ ih => rw [ar]; omega

theorem ignore (k : note y≠some 8) : ¬Anchor (app x y) := by
  rintro ⟨_,_,_,e,_,h⟩
  exact k ((congrArg note (app.inj e).2).trans h)

theorem noNew (h : Kept (app (app (app S a) b) x)) :
    ¬ Anchor (app (app a x) (app b x)) := by
  rintro ⟨u,v,t,e,w,k⟩
  have j := Backwards.freshly h ((congrArg note (app.inj e).2).trans k)
  have f := (app.inj (app.inj e).1).1
  rw [f] at j
  omega

theorem square (h : Clean.Head x y) (k : Kept x) (c : (Relay.Look.scan x).2=none) (p : Ink x f d) :
    ∃ g e, Ink y g e ∧ Mirror x f g := by
  induction h generalizing f d with
  | fire a b x =>
    cases p with
    | coin j =>
      refine ⟨_,_,empty _,?_⟩
      intro m
      cases u : m j
      · exact .inr ⟨by simp only [u,Bool.false_eq_true,ite_false];exact Free.same _,by simp only [u,Bool.false_eq_true,ite_false];rfl⟩
      · exact .inl (by simp [u])
    | fork u v =>
      cases u with
      | fork r s =>
        cases r with
        | fork t z =>
          cases t
          have off := (Early.missing c).2
          refine ⟨_,_,.fork (.fork z v (fun a => (ignore off a).elim))
            (.fork s v (fun a => (ignore off a).elim)) (fun a => (noNew k a).elim),?_⟩
          intro m
          exact .inr ⟨.cons (z.path m) (.cons (s.path m) (.cons (v.path m) .nil)),rfl⟩
  | left t e ih =>
    cases p with
    | coin =>
      have g := high e
      simp [ar] at g
    | fork u v =>
      obtain ⟨low,off⟩ := Early.missing c
      obtain ⟨g,l,w,q⟩ := ih k.left low u
      refine ⟨_,_,.fork w v (fun a => (ignore off a).elim),?_⟩
      intro m
      rcases q m with s|⟨r,j⟩
      · exact .inl (congrArg (fun y => app y _) s)
      · exact .inr ⟨extend r (v.path m),(Growth.delta j [_]).1⟩

theorem seek (s : Seek x y) (k : Kept x) (g : Good x) (p : Ink x f d)
    (endOK : ∀ z, Path y z → ¬ Clear z) :
    ∃ u e, Ink y u e ∧ ∀ m, Seek (f m) (u m) := by
  induction s generalizing f d with
  | stop => exact ⟨_,_,p,fun m => .stop (endOK _ (p.path m))⟩
  | more off h _ ih =>
    obtain ⟨t,l,j,r⟩ := square (Clean.head h) k off.1 p
    have q := Path.more (headStep h) (.nil _)
    obtain ⟨u,e,v,w⟩ := ih (k.down q) (g.down q) j endOK
    refine ⟨u,e,v,?_⟩
    intro m
    rcases r m with a|⟨c,b⟩
    · rw [a];exact w m
    · rcases (g _ (.nil _)).2 with o|o
      · exact (o.stop off).elim
      · exact .more (o _ c) b (w m)

#print axioms Fixed50.Residue.start
#print axioms Fixed50.Residue.Paint.path
#print axioms Fixed50.Residue.Paint.quiet
#print axioms Fixed50.Residue.Paint.only
#print axioms Fixed50.Residue.Paint.more
#print axioms Fixed50.Residue.square
#print axioms Fixed50.Residue.seek
end Fixed50.Residue
