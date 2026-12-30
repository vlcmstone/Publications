import ArticleDispatch

/- Endpoint of a masked displacement. The control along the path need
   not be reconstructed when applying a path certificate. All fields of
   the final tape, including explicit zeros, are determined by the shape
   of the walk. -/
namespace ArticleMotion
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleTable
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
noncomputable section

def slide (t : Fin 828) (d : Bool) : Nat → C → C
 | 0,c => ⟨t,c.a,c.left,c.right⟩
 | k+1,c => slide t d k (Tape.move c t c.a d)

theorem forget (t s : Fin 828) (d : Bool) (n : Nat) (c : C) :
    slide t d n {c with q := s} = slide t d n c := by
  cases n <;> rfl

theorem ignore (t s : Fin 828) (w d : Bool) (n : Nat) (c : C) :
    slide t d n (Tape.move c s w d) = slide t d n (Tape.move c t w d) := by
  cases d
  · exact forget t s false n (Tape.move c t w false)
  · exact forget t s true n (Tape.move c t w true)

theorem endpoint {d n c y} (p : Cross d n c y) (t : Fin 828) (h : y.q.val=t.val) :
    y=slide t d n c := by
  induction p with
  | done c => cases c; obtain rfl := Fin.ext h; rfl
  | @next c r k y _ _ _ _ ih =>
    rw [slide,← ignore t r]
    exact ih h

def segment (c : C) (t : Fin 828) (w d : Bool) (k : Nat) : C :=
  slide t d k (Tape.move c t w d)

theorem checked (c : C) (t : Fin 828) (w d : Bool) (k m : Nat)
    (test : check ⟨c.q.val,c.a.toNat,w.toNat,d.toNat,k+1,2*m,t.val⟩=true)
    (ok : allowed k m (ahead c d)) :
    Walk c (k+1) (segment c t w d k) := by
  simp only [check,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2),
    Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨_,_,_,_,_,_,_,lt⟩,h⟩,rest⟩ := test
  let r : Fin 828 := ⟨(slot (2*c.q.val+c.a.toNat)-1)/4,lt⟩
  have act := ArticlePhysical.read c.q r c.a w d h
  have b := ArticleWalk.advance c r w d
  have bits : allowed k m ((Tape.move c r w d).a :: ahead (Tape.move c r w d) d) := by
    rw [b.2.1,b.2.2]
    exact (padded _ _ _).mpr ok
  obtain ⟨y,p,u⟩ := intermediate d t.val k m (Tape.move c r w d)
    (by rw [b.1]; exact rest) bits
  have same := endpoint p t u
  rw [ignore] at same
  refine .next act ?_
  unfold segment
  rw [← same]
  exact cross p

theorem suffix {y : C} {n : Nat} (c : C) (t : Fin 828) (w d : Bool) (k m : Nat)
    (test : check ⟨c.q.val,c.a.toNat,w.toNat,d.toNat,k+1,2*m,t.val⟩=true)
    (ok : allowed k m (ahead c d)) (tail : Walk (segment c t w d k) n y) :
    Walk c (k+1+n) y :=
  concat (checked c t w d k m test ok) tail

end
end ArticleMotion
#print axioms ArticleMotion.endpoint
#print axioms ArticleMotion.checked
#print axioms ArticleMotion.suffix
