import ArticleLayout

/- Read equivalence on the *left* ray of the loaded machine. We never
   discard the far nonzero marks or normalise the right output tape.
   A finite window with extra left blanks can be used to prove an exact
   walk on the actual configuration, preserving its length. -/
namespace ArticleMargin
open ArticleWalk ArticleDispatch ArticlePhysical Fixed50 Relay
set_option maxHeartbeats 1500000
noncomputable section

def Same (u v : Word) : Prop := ∀ i, Tape.top (u.drop i) = Tape.top (v.drop i)
def Match (c d : C) : Prop :=
  c.q=d.q ∧ c.a=d.a ∧ c.right=d.right ∧ Same c.left d.left

variable {u v w : Word} {c d e : C} {k : Nat}
theorem Same.refl (u : Word) : Same u u := fun _ => rfl
theorem Same.symm (h : Same u v) : Same v u := fun i => (h i).symm
theorem Same.trans (h : Same u v) (g : Same v w) : Same u w :=
  fun i => (h i).trans (g i)
theorem Same.cons (h : Same u v) (b : Bool) : Same (b::u) (b::v) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem Same.drop (h : Same u v) (n : Nat) : Same (u.drop n) (v.drop n) := by
  intro i
  rw [List.drop_drop,List.drop_drop]
  exact h _
theorem Same.tail (h : Same u v) : Same u.tail v.tail := by
  simpa only [List.drop_one] using h.drop 1
theorem Same.prepend (h : Same u v) (x : Word) : Same (x++u) (x++v) := by
  induction x with
  | nil => exact h
  | cons a _ ih => exact ih.cons a

theorem blank (n : Nat) : Same (List.replicate n false) [] := by
  induction n with
  | zero => exact .refl []
  | succ n ih =>
    intro i
    rw [List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => simpa only [List.drop_succ_cons,List.drop_nil] using ih i

theorem enlarge (u : Word) (n : Nat) : Same (u++List.replicate n false) u := by
  simpa only [List.append_nil] using (blank n).prepend u

theorem Match.refl (c : C) : Match c c := ⟨rfl,rfl,rfl,.refl _⟩
theorem Match.symm (h : Match c d) : Match d c :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩
theorem Match.trans (h : Match c d) (g : Match d e) : Match c e :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.1.trans g.2.2.1,h.2.2.2.trans g.2.2.2⟩

theorem Match.move (h : Match c d) (q : Fin 828) (b a : Bool) :
    Match (Tape.move c q b a) (Tape.move d q b a) := by
  cases a
  · exact ⟨rfl,h.2.2.2 0,congrArg (List.cons b) h.2.2.1,h.2.2.2.tail⟩
  · exact ⟨rfl,congrArg Tape.top h.2.2.1,congrArg List.tail h.2.2.1,h.2.2.2.cons b⟩

theorem transfer (a : Walk c k d) (r : Match c e) : ∃ f, Walk e k f ∧ Match d f := by
  induction a generalizing e with
  | done => exact ⟨_,.done _,r⟩
  | @next c q w b n y t _ ih =>
    obtain ⟨f,s,h⟩ := ih (r.move q w b)
    rw [r.1,r.2.1] at t
    exact ⟨f,.next t s,h⟩

theorem observe (h : Match c d) (z : Word) : End c z ↔ End d z := by
  unfold End
  rw [h.1,h.2.1,h.2.2.1]

end
end ArticleMargin
#print axioms ArticleMargin.enlarge
#print axioms ArticleMargin.transfer
#print axioms ArticleMargin.observe
