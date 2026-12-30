import RouteLayout
namespace RouteLive
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord BinaryPacket
open RouteEdges RouteWriter RouteHeader RouteLayout
open RouteCPU (State)
open RouteSerial (Bits)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {v w h u r l d : Wd} {ps : List Part} {p : Part} {i pc : Nat}

/-- A distance in units of the B budget, without any requirement that
    the intervening packets contain as many syntactic letters. -/
def View (R : Dir → Wd → Wd → Prop) (i : Nat) (v w : Wd) :=
  ∃ x y, w=x++y ∧ Packet R x i ∧ ∀ l, R C l y → R A l v
def vec (s : State) : Nat → RouteSerial.Bits
 | 0 => s.x
 | 1 => s.y
 | 2 => s.r
 | 3 => s.l
 | 4 => s.q
 | 5 => s.z
 | _ => []
def field (s : State) (i : Nat) :=
  if i = 6 then [a0] else BinaryStack.lane false (RouteStack.physical (vec s i))
def Sound (R : Dir → Wd → Wd → Prop) (s : State) (r : Wd) :=
  ∃ h w, r=h++w ∧ Header s.pc rules 3 h ∧ ∀ i, i<7 → View R (11*i) (field s i) w

include sys
theorem packet (g : Deck ps w) : Packet R w (11*ps.length) := by
  induction g with
  | nil => exact BinaryPacket.plain sys 0
  | @put p ps w ts a b _ ih =>
    rw [List.length_cons,show 11*(ps.length+1)=p.k+1+11*ps.length by omega]
    exact Packet.seq (RouteHop.pieceCost sys b ts) ih

theorem position (g : Deck ps w) (a : ps[i]?=some p) :
    ∃ x y ts, w = x ++ (piece p ts ++ y) ∧ p.k=10 ∧ RouteHop.ok p ∧
       Packet R x (11*i) ∧ Packet R y (11*(ps.length-(i+1))) := by
  induction g generalizing i with
  | nil => simp at a
  | @put t ps w ts b c g ih =>
    cases i with
    | zero =>
      simp at a; subst t
      refine ⟨[],w,ts,rfl,b,c,BinaryPacket.plain sys 0,?_⟩
      rw [List.length_cons,Nat.add_sub_cancel]
      exact packet sys g
    | succ i =>
      obtain ⟨x,y,d,rfl,m,n,u,f⟩ := ih (i:=i) a
      refine ⟨piece t ts ++ x,y,d,by rw [List.append_assoc],m,n,?_,?_⟩
      · rw [show 11*(i+1)=t.k+1+11*i by omega]
        exact Packet.seq (RouteHop.pieceCost sys c ts) u
      · rw [List.length_cons,Nat.add_sub_add_right]
        exact f

theorem old {s : State} (g : Sound R s r) (a : i<7) : View R (153+11*i) (field s i) r := by
  obtain ⟨x,y,rfl,j,m⟩ := g
  obtain ⟨u,v,rfl,k,c⟩ := m i a
  exact ⟨x++u,v,by rw [List.append_assoc],Packet.seq (RouteHeader.cost sys j) k,c⟩

theorem hop (g : Deck ps w) (len : ps.length=7) (a : i<7) (atI : ps[i]?=some p)
    (step : p.h=229) (base : View R (153+11*i) v r)
    (put : ∀ l, R A (RouteHop.pay p++l) v → R A l u) :
    View R (11*i) u (w++r) := by
  obtain ⟨x,y,ts,rfl,m,n,b,f⟩ := position sys g atI
  obtain ⟨z,t,rfl,k,c⟩ := base
  refine ⟨x,_,by rw [List.append_assoc],b,?_⟩
  intro l e
  rw [List.append_assoc,← List.append_assoc y] at e
  exact put l (c _ (RouteHop.jump sys n (by omega) (Packet.seq f k) e))

def slack (i : Nat) := if i=6 then 1 else 0
omit sys in
theorem endInfo (i : Nat) (a : i<7) :
    ∃ p, endList[i]?=some p ∧ p.h=10+11*(6-i)+1+slack i ∧ p.ds=[] ∧ p.delay=0 := by
  have b : ∀ j : Fin 7, (endList[j.val]?).any (fun t =>
     t.h == 10+11*(6-j.val)+1+slack j.val && t.ds.isEmpty && t.delay == 0) = true := by decide
  specialize b ⟨i,a⟩
  simp at b
  first | exact b | grind

theorem terminal (i : Nat) (a : i<7) :
    View R (153+11*i) (Indexed.os (2-slack i)) RouteCount.ending := by
  obtain ⟨p,atI,n,b,c⟩ := endInfo i a
  obtain ⟨x,y,ts,z,k,ok,pre,post⟩ := position sys ends atI
  rw [show endList.length=7 by rfl,show 7-(i+1)=6-i by omega] at post
  change View R _ _ ((RouteCount.gap 153 ++ endWords) ++ Indexed.os 3)
  rw [z]
  refine ⟨RouteCount.gap 153 ++ x,(piece p ts ++ y) ++ Indexed.os 3,by simp [List.append_assoc],
    Packet.seq (RouteHop.homogeneous sys (firstGap 152 (by decide))) pre,?_⟩
  intro l e
  rw [List.append_assoc] at e
  have f := RouteHop.terminal sys (r:=[]) ok b c (c:=slack i) (by omega)
    (by unfold slack; split <;> decide) post (l:=l) (ts:=ts) (by rw [List.append_nil]; exact e)
  rwa [List.append_nil] at f

omit sys in
theorem basalInfo (i : Nat) (a : i<7) :
    basal[i]?=some (bank (if i=6 then [] else [1,1])) := by
  have b : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases b with b|b|b|b|b|b|b <;> subst i <;> rfl

theorem bottom :
    Sound R (RouteCPU.beginState []) RouteCount.suffix := by
  change Sound _ _ (((RouteCount.front ++ RouteCount.bank [1,1]) ++ RouteCount.lane []) ++ _)
  rw [List.append_assoc,List.append_assoc,← List.append_assoc (RouteCount.bank [1,1])]
  refine ⟨_,_,rfl,RouteLayout.front,?_⟩
  intro i a
  refine hop sys base rfl a (basalInfo i a) rfl (terminal sys i a) ?_
  intro l e
  by_cases b : i=6
  · subst i
    exact (giveOut sys 1).left (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) e))
  · rw [ite_eq_right b] at e
    rw [field,ite_eq_right b]
    have m : vec (RouteCPU.beginState []) i = [] := by
      have j : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases j with j|j|j|j|j|j <;> subst i <;> rfl
    rw [m]
    rw [slack,ite_eq_right b] at e
    exact (RouteParts.packet sys [1,1]).2.left (r:=[a0])
      (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) e))
#print axioms position
#print axioms hop
#print axioms terminal
#print axioms bottom
end RouteLive
