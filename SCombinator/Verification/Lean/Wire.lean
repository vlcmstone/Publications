import Feedback
import Grove
namespace Wire
open Head45 Head45.Term Return47 Routes60 Dir Indexed Grove
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def Pay (d k : Nat) (x : Wd) := ∀ {u p q l r},
  At u p q A (x++(ls d++l)) (Indexed.os k++r) → At u p q A l r
variable {u p q z : Term} {d m k : Nat} {x l r : Wd}
theorem write (h : Mirror m x) (e : Pay d k x)
    (g : Go u (sender d m k x) z) (fl : Left p l z) (fr : Right q r z) :
    At u p q A l (wire m x :: (ls d ++ r)) := by
  have t := act (i:=A) (w:=Grove.payload d m k x) g fl fr
  simp only [Grove.payload,List.append_assoc,List.cons_append] at t
  exact e (ra (inside h (left (i:=B) (w:=mid m x) (zerosL (k+1) t))))
theorem safe (h : Mirror m x) (e : Pay d k x) (z : Term) :
    Feedback.Safe (sender d m k x) z := by
  intro y _
  have g : Go (sender d m k x ⬝ y) (sender d m k x) y := ⟨0,fun _ => ⟨_,rfl⟩⟩
  have fl : Left y [] y := fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨v,j,f,_⟩ := write h e g fl (show Right y [] y from ident _)
  exact ⟨v,j.thenGo (f v)⟩
theorem read (h : Mirror m x) (a : At u p q B l (wire m x :: (ls d ++ r))) :
    At u p q B (x ++ l) r := by
  exact drainL d (inside h (rightStep (i:=B) (w:=mid m x) a))
theorem giveMirror (n : Nat) : Mirror (n+1) [give n] := by
  intro u p q l r h
  exact pair n (lb (giveB n h))
theorem givePay (n : Nat) : Pay n 0 [give n] := by
  intro u p q l r h
  induction n generalizing u p q l r with
  | zero => exact giveA 0 h
  | succ n ih =>
    have j := giveA (n+1) h
    have f (m : Nat) (t : At u p q A (ls m ++ l) (Indexed.os m ++ r)) : At u p q A l r := by
      induction m with
      | zero => exact t
      | succ _ step => exact step (ra (lb t))
    exact f _ j
theorem lMirror : Mirror 0 [b0] := fun h => rb h
theorem lPay : Pay 0 1 [b0] := fun h => ra (lb h)
theorem glMirror : Mirror 0 [g0,b0] := fun h => rb (cb (rg h))
theorem glPay : Pay 0 1 [g0,b0] := fun h => ra (lb (ca (lg h)))
#print axioms write
#print axioms safe
#print axioms read
#print axioms givePay
end Wire
