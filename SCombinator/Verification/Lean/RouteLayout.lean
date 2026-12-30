import RouteHeader
namespace RouteLayout
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord BinaryPacket
open RouteEdges RouteWriter RouteHeader
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
inductive Deck : List Part → Wd → Prop
 | nil : Deck [] []
 | put {p : Part} {ps w} (ts : List Part) : p.k=10 → RouteHop.ok p →
     Deck ps w → Deck (p::ps) (piece p ts ++ w)

def batch (e : Edge) : List Part :=
 [RouteEdges.payload 0 e.x,RouteEdges.payload 0 e.y,RouteEdges.payload 0 e.r,RouteEdges.payload 0 e.l,
  RouteEdges.payload 0 e.q,RouteEdges.payload 0 e.z,RouteEdges.payload 0 .hold]
theorem indexed : rules.map Edge.index = List.range 50 := by rfl
theorem count : rules.length = 50 := by rfl
def IndexedTail : List Edge → Prop
 | [] => True
 | a::r => 50-a.index=r.length+1 ∧ IndexedTail r
theorem index : IndexedTail rules := by simp [rules,IndexedTail]
theorem valid (g : Nat) (a : Edit) : RouteHop.ok (RouteEdges.payload g a) := by
  cases a with
  | pop | hold => exact (by decide : 1≤10)
  | push b => cases b <;> exact Nat.le_refl 10
variable {s : List Edge} {v u w : Wd} {e : Edge} {ps : List Part}
theorem tailDeck (a : List Edit) (c : Nat) :
    Deck (a.map (RouteEdges.payload 0)) (rows c (a.map (RouteEdges.payload 0))) := by
  induction a generalizing c with
  | nil => exact .nil
  | cons x s ih =>
    exact .put (s.map (RouteEdges.payload 0)) rfl (valid 0 x) (ih _)

theorem split (e : Edge) (s : List Edge) (c k : Nat) (h : IndexedTail s) :
   ∃ x y, rows c (plan e k s) = x++y ∧ Header e.dest s (k*3) x ∧ Deck (batch e) y := by
  induction s generalizing c k with
  | nil =>
    let t := RouteEdges.payload (k*3) e.x
    let a := [e.y,e.r,e.l,e.q,e.z,.hold]
    let r := a.map (RouteEdges.payload 0)
    refine ⟨space t c,piece t r ++ rows (out t r) r,rfl,.done (spaceWeight t c),?_⟩
    exact .put r rfl (valid 0 e.x) (tailDeck a _)
  | cons a s ih =>
    rw [IndexedTail] at h
    rw [plan]
    split
    · rename_i eq
      rw [h.1]
      let t : Part := ⟨k*3,3*(s.length+1)+11*a.lane-1,3*a.skip,2,[]⟩
      let r := plan e 0 s
      obtain ⟨x,y,z,j,b⟩ := ih (out t r) 0 h.2
      refine ⟨space t c ++ (piece t r ++ x),y,?_,.place r (by simpa using eq) (spaceWeight t c) j,b⟩
      change space t c ++ (piece t r ++ rows (out t r) r) = _
      rw [z,List.append_assoc,List.append_assoc]
    · rename_i ne
      obtain ⟨x,y,z,j,b⟩ := ih c (k+1) h.2
      rw [Nat.succ_mul] at j
      exact ⟨x,y,z,.absent (by simpa using ne) j,b⟩

theorem writer (e : Edge) :
   ∃ x y, (compiled e).add = x++y ∧ Header e.dest rules 3 x ∧ Deck (batch e) y :=
   split e rules 0 1 index

def slot (h r k : Nat) (ds : List Stride.Digit) : Part := ⟨0,h,r-1,k,ds⟩
theorem same (h r k : Nat) (ds : List Stride.Digit) (p : h+(1+3*ds.length)+1<256) :
   RouteCount.slot h r k ds = piece (slot h r k ds) [slot h r k ds] := by
  rw [RouteCount.actual _ _ _ _ p]
  simp [piece,slot,out,RouteParts.tail]
theorem firstGap (k : Nat) (h : k<256) : Hom A (RouteCount.gap (k+1)) (k+1) k := by
  rw [RouteCount.gap,Nat.add_sub_cancel,← BinaryCount.expansion _ _ _ (by exact h)]
  exact rightUnit (numeric _ _)

theorem front : Header 0 rules 3 RouteCount.front := by
  rw [RouteCount.front,same _ _ _ _ (by decide),same _ _ _ _ (by decide),List.append_assoc,List.append_assoc]
  refine .place _ rfl (firstGap 2 (by decide)) ?_
  refine Header.place (u:=[]) (w:=RouteCount.gap 144) [slot 212 1 2 []] rfl (Hom.nil (i:=A)) ?_
  repeat' refine Header.absent (by decide) ?_
  exact .done (firstGap 143 (by decide))

def bank := slot 229 1 10
theorem insert (d : List Stride.Digit) (h : d.length ≤ 3) (v : Deck ps w) :
   Deck (bank d :: ps) (RouteCount.lane d ++ w) := by
  unfold RouteCount.lane
  rw [same _ _ _ _ (by omega)]
  exact .put _ rfl (show 1+3*d.length ≤ 10 by omega) v
def basal := [bank [1,1],bank [1,1],bank [1,1],bank [1,1],bank [1,1],bank [1,1],bank []]
theorem base :
    Deck basal (RouteCount.bank [1,1] ++ RouteCount.lane []) := by
  have a := insert [] (by decide) Deck.nil
  rw [List.append_nil] at a
  exact insert _ (by decide) (insert _ (by decide) (insert _ (by decide)
    (insert _ (by decide) (insert _ (by decide) (insert _ (by decide) a)))))
def push (b : Bool) : Edge :=
  ⟨0,0,0,0,0,.push b,.hold,.hold,.hold,.hold,.hold,none⟩
theorem input (b : Bool) :
   Deck (batch (push b)) (RouteCount.lane (RouteCount.bit b) ++ RouteCount.bank []) :=
  insert (RouteCount.bit b) (by cases b <;> decide) (insert [] (by decide) (insert [] (by decide)
    (insert [] (by decide) (insert [] (by decide) (insert [] (by decide) (insert [] (by decide) .nil))))))

def endList : List Part := [77,66,55,44,33,22,12].map (fun h => slot h 1 10 [])
def endWords := [77,66,55,44,33,22,12].flatMap (fun n => RouteCount.slot n 1 10 [])
theorem ends : Deck endList endWords := by
  have a : ∀ l : List Nat, (∀ h ∈ l, h ≤ 77) →
    Deck (l.map (fun h => slot h 1 10 [])) (l.flatMap (fun h => RouteCount.slot h 1 10 [])) := by
    intro l
    induction l with
    | nil => exact fun _ => .nil
    | cons h l ih =>
      intro ok
      have g := ok h (by simp)
      rw [List.map_cons,List.flatMap_cons,same _ _ _ _ (by simp; omega)]
      exact .put _ rfl (by exact (by decide : 1 ≤ 10)) (ih (fun t m => ok t (by simp [m])))
  exact a _ (by decide)
#print axioms writer
#print axioms front
#print axioms base
#print axioms input
#print axioms ends
end RouteLayout
