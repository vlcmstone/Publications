import RouteLookup
namespace RouteCPU
open RouteSerial PostBridge
open ReadoutH (frame)
open LogProof (readTape)
open Tape (top TM Cfg move)
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable {n : Nat} {M : TM n} {p : Fin n} {c : Cfg n} {s : State}
def AtScan (M : TM n) (p : Fin n) (c : Cfg n) (s : State) :=
  ∃ r q, s = ⟨5,rom M p,[],r,c.left,q,[],[]⟩ ∧
  feed r = feed (c.a::c.right) ∧ r.length ≤ c.right.length+1 ∧
  value q = (perm p c.q).val ∧ q.length ≤ width n

theorem padded (x : Bits) : feed x = feed (top x :: x.tail) := (PostBridge.padded x).symm
theorem rightPart {r v : Bits} {a : Bool} (h : feed r = feed (a::v)) :
    feed r.tail = feed v := by rw [← tl,h,tl]; rfl

theorem locate (h : AtScan M p c s) :
  ∃ u v r j, rom M p = u ++ (encode p (M c.q c.a) ++ v) ∧
    feed r = feed (c.a::c.right) ∧ r.length ≤ c.right.length+1 ∧
    0 < j ∧ j ≤ 7*(rom M p).length+5 ∧
    Steps s j ⟨25,encode p (M c.q c.a) ++ v,u.reverse,r,c.left,[],[],[]⟩ := by
  obtain ⟨r,q,rfl,a,b,hq,lq⟩ := h
  obtain ⟨left,right,t,k⟩ := select M p c.q c.a
  let u := left.flatMap (encode p)
  let v := right.flatMap (encode p)
  have f : rom M p = u ++ (encode p (M c.q c.a) ++ v) := by
    rw [rom,t,List.flatMap_append,List.flatMap_cons]
  have z : top r = c.a := by rw [← hd,a]; rfl
  have g : value (top r::q) = left.length := by rw [k,value,value,hq,z,addressOK]
  have count : (entries M p).length = 2*n := by rw [entries,pairCount,List.length_finRange]
  have b₁ : left.length ≤ 2*n := by rw [t,List.length_append,List.length_cons] at count; omega
  have b₂ : u.length ≤ (rom M p).length := by rw [f,List.length_append]; omega
  have b₃ : 2*n ≤ (rom M p).length := by rw [rom,recordSize,count]; omega
  have b₄ : width n ≤ n := by
    have := Nat.log2_le_self (n-1)
    have := p.isLt
    unfold width; omega
  have price := seekBound (rom M p) (top r::q) p left (by simp [lq]) b₁ b₂
  refine ⟨u,v,r,seekTime p left (top r::q)+1,f,a,b,by omega,by omega,?_⟩
  have d := seek (encode p (M c.q c.a) ++ v) [] r c.left (top r::q) [] p left g
  rw [f]
  simp only [List.append_nil] at d
  exact .go rfl d

def movedR (r l : Bits) (b d : Bool) := if d then r.tail else top l::b::r.tail
def movedL (l : Bits) (b d : Bool) := if d then b::l else l.tail
theorem doMove (r l v y : Bits) (b d : Bool) :
    Steps ⟨25,true::b::d::v,y,r,l,[],[],[]⟩ (if d then 4 else 5)
      ⟨38,v,d::b::true::y,movedR r l b d,movedL l b d,[],[],[]⟩ := by
  cases b <;> cases d
  all_goals first
    | exact .go rfl (.go rfl (.go rfl (.go rfl (.nil _))))
    | exact .go rfl (.go rfl (.go rfl (.go rfl (.go rfl (.nil _)))))

theorem commit (u v r l : Bits) (p j : Fin n) (b d : Bool) :
    let full := u ++ (encode p (some (j,b,d)) ++ v)
    ∃ k, k ≤ 2*full.length+3 ∧
      Steps ⟨25,encode p (some (j,b,d)) ++ v,u.reverse,r,l,[],[],[]⟩ k
        ⟨5,full,[],movedR r l b d,movedL l b d,address p j,[],[]⟩ := by
  let w := (address p j).reverse
  let a := (frame w).reverse ++ (d::b::true::u.reverse)
  have m := doMove r l (frame w ++ v) u.reverse b d
  have t := pairs v (d::b::true::u.reverse) (movedR r l b d) (movedL l b d) [] [] [] w
  rw [List.append_nil,show w.reverse = address p j by simp [w]] at t
  have z := (m.cat t).cat (restore v a _ _ _ _ _)
  have e : a.reverse++v = u ++ (encode p (some (j,b,d)) ++ v) := by
    simp [a,w,encode]
  rw [e] at z
  refine ⟨_,?_,z⟩
  simp only [encode,a,w,List.length_append,List.length_cons,List.length_reverse]
  split <;> omega

theorem cycle (h : AtScan M p c s) {j : Fin n} {b d : Bool}
    (tr : M c.q c.a = some (j,b,d)) :
    ∃ t k, 0 < k ∧ k ≤ 10*((rom M p).length+1) ∧ Steps s k t ∧ AtScan M p (move c j b d) t := by
  obtain ⟨u,v,r,i,tab,align,lr,hi,cost,g⟩ := locate h
  rw [tr] at tab g
  obtain ⟨a,ca,f⟩ := commit u v r c.left p j b d
  rw [← tab] at ca f
  refine ⟨_,i+a,by omega,by omega,g.cat f,movedR r c.left b d,address p j,?_,?_,?_,?_,?_⟩
  · cases d <;> rfl
  · have e := rightPart align
    cases d
    · simp [move,movedR,feed,e]
    · simpa [move,movedR,e] using padded c.right
  · cases d <;> simp [move,movedR] <;> omega
  · cases d <;> exact addressOK p j
  · simp [address]

theorem emit (r x y l o : Bits) :
   ∃ t i, i ≤ r.length+1 ∧ Steps ⟨45,x,y,r,l,[],[],o⟩ i t ∧ Halt t (o++readTape r) := by
  induction r using LogProof.readTape.induct generalizing o with
  | case1 b r ih =>
    obtain ⟨t,i,k,g,h⟩ := ih (o++[b])
    rw [List.append_assoc,List.singleton_append] at h
    exact ⟨t,i+2,by simp; omega,.go rfl (.go rfl g),h⟩
  | case2 =>
    exact ⟨_,2,by decide,.go rfl (.go rfl (.nil _)),rfl,rfl⟩
  | case3 r h₁ h₂ =>
    have a : top r = false := by cases r with
      | nil => rfl
      | cons a r => cases a with
        | false => rfl
        | true => cases r <;> grind
    have f : readTape r = [] := by cases r with
      | nil => rfl
      | cons a r => cases a <;> simp_all [readTape]
    refine ⟨⟨50,x,y,r,l,[],[],o⟩,1,by omega,.go ?_ (.nil _),rfl,?_⟩
    · simp [tick,a]
    · simp [f]

theorem stop (h : AtScan M p c s) (tr : M c.q c.a = none) :
    ∃ t k, 0 < k ∧ k ≤ 10*((rom M p).length+1)+c.right.length ∧
      Steps s k t ∧ Halt t (readTape (c.a::c.right)) := by
  obtain ⟨u,v,r,i,_,align,lr,hi,cost,g⟩ := locate h
  rw [tr] at g
  obtain ⟨t,j,hj,d,f⟩ := emit r v (false::u.reverse) c.left []
  have e := (reading _ (readTape r)).mpr rfl
  rw [align,reading] at e
  rw [List.nil_append,← e] at f
  exact ⟨t,i+(j+1),by omega,by omega,g.cat (.go rfl d),f⟩
#print axioms locate
#print axioms commit
#print axioms cycle
#print axioms emit
#print axioms stop
end RouteCPU
