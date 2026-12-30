import F50Concrete

/- The physical union law for labelled answers, not just for sizes
   of visible frontiers. The initial family uses distinct colors. -/
namespace Fixed50.PhysicalUnion
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Door Level atLevel Develop Rim side atSide)
open Relay.Look (arms scan Label walk spot)
open Relay.Service (duo)
open Relay.Early (Clear Opened Later Good Mount Promise Patch Seek Ready)
open Fixed50.Residue (Ink Col Stable Parallel)
open Fixed50.Backwards (Kept)
open Relay.Fibre (Live)
open Contract (chain)
open LeftmostH (ar)
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t f g : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {ids : List Nat} {d : Level}
open Fixed50.Cube (Mask)
open Fixed50.Residue (Unrestricted one)
open Fixed50.View (W)
open LeftmostH (Step)
variable {v : Mask → Tree} {d₀ : List Nat} {m : Mask} {e : Label n} {q : Word}

def Published (n : Nat) (x : Tree) (s : Word) := ∃ e, W n x s=some e

def New (n : Nat) (x y : Tree) (s : Word) := Published n y s ∧ ¬ Published n x s

theorem primitive (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup) :
    (∀ s m, Published n (v m) s ↔
      Published n x s ∨ ∃ i, m i=true ∧ Published n (v (one i)) s) ∧
    (∀ i a b, New n x (v (one i)) a → New n x (v (one i)) b → a=b) ∧
    (∀ m a b, New n x (v m) (a++b) → b≠[] → Published n x a) := by
  obtain ⟨u,w,g⟩ := Residue.cylinder_union
    (physical (ROM.zero p) (Numbering.normalized p M)) (init h) j d
  have E (m : Mask) (s : Word) :
      Present (ROM.zero p) (first p z) (v m) s ↔ Published n (v m) s :=
    agree (h.trans (j.path m)) s
  refine ⟨?_,?_,?_⟩
  · intro s m
    rw [← E m s]
    exact (u s m).trans (or_congr (agree h s)
      (exists_congr (fun i => and_congr Iff.rfl (E (one i) s))))
  · rintro i a b ⟨f,r⟩ ⟨t,l⟩
    exact w i a b ((E _ _).mpr f) (fun k => r ((agree h a).mp k))
      ((E _ _).mpr t) (fun k => l ((agree h b).mp k))
  · rintro m a b ⟨f,r⟩ t
    exact (agree h a).mp (g m a b ((E _ _).mpr f)
      (fun k => r ((agree h (a++b)).mp k)) t)

theorem identify (h : Path (atInput p M z) x) (q : Path x y) (r : Path x t)
    (a : W n y s=some e) (b : Published n t s) : W n t s=some e := by
  obtain ⟨v,u⟩ := b
  have law := Screen.renamed p M z
  have i := (Journal.promoted law (h.trans q) (.nil _) a).1
  have j := (Journal.promoted law (h.trans r) (.nil _) u).1
  exact u.trans (j.symm.trans i)

theorem union_W (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup) (m : Mask) (s : Word) (e : Label n) :
    W n (v m) s=some e ↔ W n x s=some e ∨
      ∃ i ∈ d₀, m i=true ∧ W n (v (one i)) s=some e := by
  constructor
  · intro a
    rcases ((primitive h j d).1 s m).mp ⟨_,a⟩ with u|⟨i,k,b⟩
    · exact .inl (identify h (j.path m) (.nil _) a u)
    have c := identify h (j.path m) (j.path (one i)) a b
    by_cases w : i ∈ d₀
    · exact .inr ⟨i,w,k,c⟩
    · left
      have u : v (one i)=x := j.quiet (fun k f => by
        have ne : k≠i := fun u => w (u ▸ f)
        simp [Residue.one,ne])
      rw [u] at c
      exact c
  · rintro (a|⟨i,_,k,b⟩)
    · exact (Journal.promoted (Screen.renamed p M z) h (j.path m) a).2
    have r : Cube.Incl d₀ (one i) m := by
      intro t _ f
      have e : t=i := of_decide_eq_true f
      rw [e];exact k
    exact (Journal.promoted (Screen.renamed p M z)
      (h.trans (j.path (one i))) (j.more r) b).2

theorem trigger (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup) (u : New n x (v m) s) :
    ∃ i ∈ d₀, m i=true ∧ New n x (v (one i)) s := by
  obtain ⟨⟨e,a⟩,b⟩ := u
  rcases (union_W h j d m s e).mp a with a|⟨i,f,r,k⟩
  · exact (b ⟨e,a⟩).elim
  · exact ⟨i,f,r,⟨e,k⟩,b⟩

theorem antichain (h : Path (atInput p M z) x)
    (j : Unrestricted x v d₀) (d : d₀.Nodup)
    (u : New n x (v m) s) (w : New n x (v m) q) (e : s <+: q) : s=q := by
  obtain ⟨r,rfl⟩ := e
  by_cases k : r=[]
  · simp [k]
  · exact (u.2 ((primitive h j d).2.2 m s r w k)).elim

theorem blankTree (x : Tree) : Unrestricted x (fun _ => x) [] := by
  induction x with
  | S => exact .leaf
  | app _ _ ih jh => exact .fork ih jh (fun h => h.elim)

theorem singleton (q : Step x y) (i : Nat) :
    ∃ w, Unrestricted x w [i] ∧ w (one i)=y := by
  induction q with
  | here =>
    exact ⟨_,.coin i _ _ _,by simp [Residue.one]⟩
  | left a _ ih =>
    obtain ⟨_,h,rfl⟩ := ih
    exact ⟨_,.fork h (blankTree a) (fun u => u.elim),rfl⟩
  | right a _ ih =>
    obtain ⟨_,h,rfl⟩ := ih
    exact ⟨_,.fork (blankTree a) h (fun u => u.elim),rfl⟩

theorem atomic_W (h : Path (atInput p M z) x)
    (f : Step x y) (a : New n x y s) (b : New n x y q) : s=q := by
  obtain ⟨_,j,rfl⟩ := singleton f 0
  exact (primitive h j (by simp)).2.1 0 s q a b

#print axioms Fixed50.PhysicalUnion.primitive
#print axioms Fixed50.PhysicalUnion.identify
#print axioms Fixed50.PhysicalUnion.union_W
#print axioms Fixed50.PhysicalUnion.trigger
#print axioms Fixed50.PhysicalUnion.antichain
#print axioms Fixed50.PhysicalUnion.blankTree
#print axioms Fixed50.PhysicalUnion.singleton
#print axioms Fixed50.PhysicalUnion.atomic_W
end Fixed50.PhysicalUnion
