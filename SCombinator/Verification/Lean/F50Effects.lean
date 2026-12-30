import F50Local

/- One physical decision bit at each column. No injectivity of colors
   and no uniqueness of the triggering bit across columns is assumed. -/
namespace Fixed50.Residue
open Bare Bare.Tree Relay Free
open Fixed50.Cube (Mask idle)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {x y : Tree} {d : List Nat} {f : Mask → Tree}

def Col (x y : Tree) := Rel (args x []) (args y [])

theorem choice (p : Ink x f d) :
    (∀ m, Col x (f m)) ∨
    ∃ j ∈ d, ∃ y, H x=some y ∧
      (∀ m : Mask, m j=false → Col x (f m)) ∧ (∀ m : Mask, m j=true → Col y (f m)) := by
  induction p with
  | leaf => exact .inl (fun _ => Free.same _)
  | coin j a b t =>
    refine .inr ⟨j,by simp,_,rfl,?_,?_⟩
    · intro m h; simp only [h,Bool.false_eq_true,ite_false];exact Free.same _
    · intro m h; simp only [h,ite_true];exact Free.same _
  | @fork a b f g l r u v _ i _ =>
    rcases i with c|⟨j,h,y,t,p,q⟩
    · exact .inl (fun m => extend (c m) (v.path m))
    · exact .inr ⟨j,List.mem_append_left _ h,_,(Growth.delta t [b]).1,
        fun m e => extend (p m e) (v.path m),fun m e => extend (q m e) (v.path m)⟩

/-- Only need stability of the two relevant columns. -/
def Stable (x : Tree) (A : Tree → Prop) :=
  ∀ y, y=x ∨ H x=some y → ∀ t, Col y t → (A t ↔ A y)

def Triggered (B : Mask → Prop) :=
  ∀ m, B m ↔ B idle ∨ ∃ j, m j=true ∧ B (one j)

theorem direct (p : Ink x f d) (A : Tree → Prop) (s : Stable x A)
    (keep : ∀ a b, Path x a → Path a b → A a → A b) : Triggered (fun m => A (f m)) := by
  intro m
  dsimp only
  have z : f idle=x := p.quiet (fun _ _ => rfl)
  constructor
  · intro h
    rcases choice p with u|⟨j,_,y,t,b,c⟩
    · left;rw [z];exact (s x (.inl rfl) _ (u m)).mp h
    · cases k : m j with
      | false => left;rw [z];exact (s x (.inl rfl) _ (b m k)).mp h
      | true =>
        right
        have v := s y (.inr t)
        exact ⟨j,k,(v _ (c (one j) (by simp [one]))).mpr ((v _ (c m k)).mp h)⟩
  · rintro (h|⟨j,k,h⟩)
    · rw [z] at h;exact keep _ _ (.nil _) (p.path m) h
    · have a : Cube.Incl d (one j) m := by
        intro i _ g
        have e : i=j := of_decide_eq_true g
        rw [e];exact k
      exact keep _ _ (p.path _) (p.more a) h

theorem Triggered.join {P Q : Mask → Prop} (p : Triggered P) (q : Triggered Q) :
    Triggered (fun m => P m ∨ Q m) := by
  intro m
  constructor
  · rintro (u|v)
    · rcases (p m).mp u with a|⟨j,k,h⟩
      · exact .inl (.inl a)
      · exact .inr ⟨j,k,.inl h⟩
    · rcases (q m).mp v with a|⟨j,k,h⟩
      · exact .inl (.inr a)
      · exact .inr ⟨j,k,.inr h⟩
  · rintro ((u|v)|⟨j,k,u|v⟩)
    · exact .inl ((p m).mpr (.inl u))
    · exact .inr ((q m).mpr (.inl v))
    · exact .inl ((p m).mpr (.inr ⟨j,k,u⟩))
    · exact .inr ((q m).mpr (.inr ⟨j,k,v⟩))

abbrev View := Mask → Word → Prop
def changed (W : View) (m : Mask) (s : Word) := W m s ∧ ¬W idle s
def side (W : View) (b : Bool) : View := fun m s => W m (b::s)

/-- Local factorization to be established for the physical W. A closed
    parent has only a direct response or a newly opened gate, with no
    child published in either case. An open parent already answers and
    its two subviews use disjoint sets of colors. -/
inductive Panel : View → Prop where
  | closed {W : View} (P Q : Mask → Prop) :
      Triggered P → Triggered Q → (∀ m, W m [] ↔ P m ∨ Q m) →
      (∀ m b s, ¬ W m (b::s)) → Panel W
  | opened {W : View} :
      (∀ m, W m []) → Panel (side W false) → Panel (side W true) →
      (∀ j, side W false (one j)=side W false idle ∨
         side W true (one j)=side W true idle) → Panel W

theorem privateSide {a b : Tree} {l r : Mask → Tree} {s t : List Nat}
    (p : Ink a l s) (q : Ink b r t) (u : (s++t).Nodup)
    (L R : Tree → Word → Prop) (j : Nat) :
    L (l (one j))=L (l idle) ∨ R (r (one j))=R (r idle) := by
  rw [p.quiet (m:=idle) (fun _ _ => rfl),q.quiet (m:=idle) (fun _ _ => rfl)]
  exact (disjoint p q u j).imp (congrArg L) (congrArg R)

variable {W : View}
theorem union (h : Panel W) (s : Word) : Triggered (fun m => W m s) := by
  induction h generalizing s with
  | closed P Q p q k a =>
    cases s with
    | nil =>
      intro m
      simp only [k]
      exact p.join q m
    | cons b s =>
      intro m
      constructor
      · intro w;exact (a _ _ _ w).elim
      · rintro (w|⟨_,_,w⟩) <;> exact (a _ _ _ w).elim
  | opened h _ _ _ l r =>
    cases s with
    | nil => exact fun m => ⟨fun _ => .inl (h idle),fun _ => h m⟩
    | cons b s => cases b; exact l s; exact r s

theorem atomic (h : Panel W) (j : Nat) :
    ∀ a b, changed W (one j) a → changed W (one j) b → a=b := by
  induction h with
  | closed P Q p q k o =>
    intro a b u v
    cases a with
    | cons => exact (o _ _ _ u.1).elim
    | nil =>
      cases b with
      | cons => exact (o _ _ _ v.1).elim
      | nil => rfl
  | @opened W root _ _ e l r =>
    have off {b : Bool} (k : side W b (one j)=side W b idle) {s} (u : changed W (one j) (b::s)) :
        False := u.2 (Eq.mp (congrFun k s) u.1)
    intro a b u v
    cases a with
    | nil => exact (u.2 (root idle)).elim
    | cons a t =>
      cases b with
      | nil => exact (v.2 (root idle)).elim
      | cons b s =>
        cases a <;> cases b
        · exact congrArg (List.cons false) (l t s u v)
        · exact ((e j).elim (fun k => off k u) (fun k => off k v)).elim
        · exact ((e j).elim (fun k => off k v) (fun k => off k u)).elim
        · exact congrArg (List.cons true) (r t s u v)

theorem ancestors (h : Panel W) (m : Mask) (a b : Word) :
    changed W m (a++b) → b≠[] → W idle a := by
  induction h generalizing a with
  | closed P Q p q k o =>
    intro g n
    cases a with
    | cons => exact (o _ _ _ g.1).elim
    | nil =>
      cases b with
      | nil => contradiction
      | cons => exact (o _ _ _ g.1).elim
  | opened root _ _ _ l r =>
    cases a with
    | nil => exact fun _ _ => root idle
    | cons a s => cases a;exact l s;exact r s

theorem labelled {α : Type} {v : Mask → Word → Option α} {target : Word → Option α}
    (h : Panel (fun m s => (v m s).isSome=true))
    (ok : ∀ m s r, v m s=some r → target s=some r) (s : Word) (m : Mask) (r : α) :
    v m s=some r ↔ v idle s=some r ∨ ∃ j, m j=true ∧ v (one j) s=some r := by
  have same (a : Mask) (k : target s=some r) (u : (v a s).isSome=true) : v a s=some r := by
    cases t : v a s with
    | none => rw [t] at u;contradiction
    | some z => exact (ok a s z t).symm.trans k
  have q := union h s m
  dsimp only at q
  constructor
  · intro k
    rcases q.mp (by rw [k];rfl) with u|⟨j,w,u⟩
    · exact .inl (same _ (ok m s r k) u)
    · exact .inr ⟨j,w,same _ (ok m s r k) u⟩
  · rintro (k|⟨j,w,k⟩)
    · exact same m (ok idle _ _ k) (q.mpr (.inl (by rw [k];rfl)))
    · exact same m (ok _ _ _ k) (q.mpr (.inr ⟨j,w,by rw [k];rfl⟩))

#print axioms Fixed50.Residue.choice
#print axioms Fixed50.Residue.direct
#print axioms Fixed50.Residue.Triggered.join
#print axioms Fixed50.Residue.privateSide
#print axioms Fixed50.Residue.union
#print axioms Fixed50.Residue.atomic
#print axioms Fixed50.Residue.ancestors
#print axioms Fixed50.Residue.labelled
end Fixed50.Residue
