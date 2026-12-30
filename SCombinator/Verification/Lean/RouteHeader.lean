import RouteLink
import RouteHop
import RouteStack
namespace RouteHeader
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord BinaryPacket
open RouteEdges RouteWriter
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
def gate (a : Edge) (s : List Edge) : Part :=
  ⟨0,3*(s.length+1)+11*a.lane-1,3*a.skip,2,[]⟩
def probe (e : Edge) := if e.lane != 6 then BinaryStack.probe else [b0,b0]
def fee (e : Edge) := BinaryPacket.payload (3*e.skip) (give 1)
inductive Header (pc : Nat) : List Edge → Nat → Wd → Prop
 | done {w k b} : Hom A w k b → Header pc [] k w
 | absent {a : Edge} {s k w} : a.owner ≠ pc → Header pc s (k+3) w → Header pc (a::s) k w
 | place {a : Edge} {s k b u w} (ts : List Part) :
     a.owner = pc → Hom A u k b → Header pc s 0 w →
     Header pc (a::s) k (u ++ (piece (gate a s) ts ++ w))

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {u v w l r : Wd} {k b pc n : Nat} {s : List Edge} {e : Edge}
theorem leading (g : Header pc s k w) :
    ∃ x y m a, w=x++y ∧ k ≤ m ∧ Hom A x m a := by
  induction g with
  | done h => exact ⟨_,[],_,_,by simp,Nat.le_refl _,h⟩
  | absent _ _ ih => obtain ⟨x,y,m,a,p,h,f⟩ := ih; exact ⟨x,y,m,a,p,by omega,f⟩
  | place _ _ h _ => exact ⟨_,_,_,_,rfl,Nat.le_refl _,h⟩

include sys
theorem cost (g : Header pc s k w) : Packet R w (k+3*s.length) := by
  induction g with
  | done h => rw [List.length_nil,Nat.mul_zero,Nat.add_zero]; exact RouteHop.homogeneous sys h
  | @absent _ s k w _ _ ih => rw [List.length_cons,show k+3*(s.length+1)=k+3+3*s.length by omega]; exact ih
  | @place a s k c x y ts h f _ ih =>
    rw [List.length_cons,show k+3*(s.length+1)=k+(3+(0+3*s.length)) by omega]
    exact Packet.seq (RouteHop.homogeneous sys f) (Packet.seq (RouteHop.pieceCost sys (t:=gate a s) (by exact Nat.le_succ 1) ts) ih)

theorem beginGap (g : Header pc s (k+1) w) (a : R B l (w++r)) :
    ∃ z, Header pc s k z ∧ R A l (z++r) := by
  induction s generalizing k w with
  | nil =>
    cases g with
    | done f =>
      obtain ⟨_,_,v,h⟩ := spendA sys f a
      exact ⟨_,.done v,h⟩
  | cons e s ih =>
    cases g with
    | absent h t =>
      obtain ⟨_,v,d⟩ := ih (k:=k+3) t a
      exact ⟨_,.absent h v,d⟩
    | place ts h f tail =>
      rw [List.append_assoc] at a
      obtain ⟨_,_,v,d⟩ := spendA sys f a
      rw [← List.append_assoc] at d
      exact ⟨_,.place ts h v tail,d⟩

theorem shave (f : Hom A u (k+n) b) {z : Wd} {d : Nat} (h : Hom B z k d)
    (a : R A (z++l) (u++r)) : ∃ v c, Hom A v n c ∧ R A l (v++r) := by
  induction k generalizing u b z d with
  | zero =>
    rw [h.zero] at a
    rw [Nat.zero_add] at f
    exact ⟨_,_,f,a⟩
  | succ k ih =>
    rw [Nat.succ_add] at f
    obtain ⟨_,_,m,t⟩ := spendB sys h a
    obtain ⟨_,_,q,y⟩ := spendA sys f t
    exact ih q m y

theorem seek (pre post : List Edge) (g : Header pc (pre++e::post) k w)
    (p : Packet R v (11*e.lane)) (h : Hom B u (k+3*pre.length) b)
    (a : R A (u++g0::probe e) (w++(v++r))) :
    if e.owner = pc then R C (fee e++probe e) r else ∃ t, R A [] t := by
  induction pre generalizing w k u b with
  | nil =>
    rw [List.nil_append] at g
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at h
    cases g with
    | absent ne tail =>
      rw [ite_eq_right ne]
      obtain ⟨x,y,m,c,rfl,lo,lift⟩ := leading tail
      rw [List.append_assoc] at a
      rw [show m=k+(m-k) by omega] at lift
      obtain ⟨_,_,q,d⟩ := shave sys lift h a
      have z := sys.left (i:=C) (w:=[]) d
      obtain ⟨_,j⟩ := RouteParts.inactive sys q (by omega) (e.lane != 6) (l:=[]) (by
        rw [List.append_nil]; exact z)
      exact ⟨_,j⟩
    | place ts eq f tail =>
      rw [ite_eq_left eq]
      rw [List.append_assoc,List.append_assoc] at a
      have d := Packet.done (RouteHop.homogeneous sys f) h a
      have t := sys.left (i:=C) (w:=[]) d
      rw [← List.append_assoc _ v] at t
      exact RouteHop.jump sys (t:=gate e post) (by exact Nat.le_succ 1)
        (by simp [gate]; omega) (Packet.seq (cost sys tail) p) t
  | cons i pre ih =>
    rw [List.cons_append] at g
    rw [List.length_cons] at h
    cases g with
    | absent _ tail =>
      rw [show k+3*(pre.length+1)=k+3+3*pre.length by omega] at h
      exact ih tail h a
    | place ts _ f tail =>
      rw [show k+3*(pre.length+1)=k+3+(0+3*pre.length) by omega] at h
      rw [List.append_assoc,List.append_assoc,← List.append_assoc] at a
      have pk : Packet R _ (k+3) := Packet.seq (RouteHop.homogeneous sys f)
         (RouteHop.pieceCost sys (t:=gate i (pre++e::post)) (by exact Nat.le_succ 1) ts)
      obtain ⟨_,_,q,d⟩ := pk h a
      exact ih tail q d

theorem start (e : Edge) (a : R B (compiled e).ask ((compiled e).ask++r)) :
    ∃ z d, Hom B z (3*e.index+2) d ∧ R B (z++g0::probe e) r := by
  change R B (mass B (3*e.index+2) ++ g0::probe e) ((mass B (3*e.index+2) ++ g0::probe e)++r) at a
  rw [List.append_assoc] at a
  obtain ⟨z,d,f,t⟩ := installB sys (numeric _ _) a
  refine ⟨z,d,f,?_⟩
  unfold probe at t ⊢
  split at t <;> rename_i eq
  · rw [ite_eq_left eq]
    have q := sys.right (i:=B) (w:=[]) (sys.peek (i:=B) (w:=[]) (sys.right (i:=C) (w:=[]) t))
    exact stripB sys 2 (sys.peek (i:=B) (w:=[]) (sys.right (i:=C) (w:=[]) q))
  · rw [ite_eq_right eq]
    exact stripB sys 2 (sys.peek (i:=B) (w:=[]) (sys.right (i:=C) (w:=[]) t))
#print axioms cost
#print axioms beginGap
#print axioms seek
#print axioms start
end RouteHeader
