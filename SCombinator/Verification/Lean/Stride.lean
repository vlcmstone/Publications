import Sweep145
namespace Stride
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {u p q x z : Term} {l r : Wd} {m i j n : Nat}
abbrev Digit := Fin 3
def U (n : Digit) := [b0,give n.val]
def X (m : Nat) (n : Digit) := ls m ++ g0::U n
def Pn (m : Nat) (n : Digit) := wire (n.val+1) (X m n)
def tile (m : Nat) (n : Digit) := Pn m n :: (ls n.val ++ Indexed.os (m+4-n.val))
theorem lsAdd (a b : Nat) : ls (a+b) = ls a ++ ls b := addLs _ _ _
theorem osAdd (a b : Nat) : Indexed.os (a+b) = Indexed.os a ++ Indexed.os b := addLs _ _ _
theorem mir (m : Nat) (n : Digit) : Mirror (n.val+1) (X m n) := by
 intro u p q l r h
 rw [X,List.append_assoc] at h
 exact Wire.giveMirror n.val (rb (cb (rg (drainL m h))))
theorem pay (m : Nat) (n : Digit) : Wire.Pay n.val (m+1) (X m n) := by
 intro u p q l r h
 rw [X,List.append_assoc,osAdd,List.append_assoc] at h
 have aux (k : Nat) {s t : Wd} (v : At u p q A (ls k ++ s) (Indexed.os k ++ t)) :
     At u p q A s t := by
    induction k with
    | zero => exact v
    | succ k ih => exact ih (ra (lb v))
 exact Wire.givePay n.val (ra (lb (ca (lg (aux m h)))))
theorem pushTile (m : Nat) (n : Digit)
 (h : At u p q A (tile m n ++ l) (Indexed.os (m+2) ++ r)) :
 At u p q A l r := by
 rw [tile,List.cons_append,List.append_assoc] at h
 have a := left (i:=B) (w:=mid (n.val+1) (X m n)) h
 exact zerosL _ (pay m n (ra (inside (mir m n) a)))
def stream (m : Nat) (v : List Digit) := v.flatMap (tile m)
def pen (m : Nat) (v : List Digit) := op A (Indexed.os ((m+2)*v.length) ++ stream m v)
theorem pushAll (m : Nat) (v : List Digit)
 (h : At u p q A (stream m v ++ l) (Indexed.os ((m+2)*v.length) ++ r)) :
 At u p q A l r := by
 induction v with
 | nil => simpa [stream] using h
 | cons n v ih =>
   rw [stream,List.flatMap_cons,List.append_assoc,List.length_cons,Nat.mul_succ,
       Nat.add_comm ((m+2)*v.length),osAdd,List.append_assoc] at h
   exact ih (pushTile m n h)
theorem write (m : Nat) (v : List Digit)
 (g : Go u (pen m v) x) (a : Left p l x) (b : Right q r x) :
 At u p q A l (stream m v ++ r) := by
 have h := act (i:=A) (w:=Indexed.os ((m+2)*v.length) ++ stream m v) g a b
 rw [List.append_assoc,List.append_assoc] at h
 exact pushAll m v (zerosL _ h)
theorem safe (m : Nat) (v : List Digit) (y : Term) : Feedback.Safe (pen m v) y := by
 intro z _
 obtain ⟨w,j,f,_⟩ := write m v (show Go (pen m v ⬝ z) (pen m v) z from ⟨0,fun _ => ⟨_,rfl⟩⟩)
   (show Left z [] z from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩) (show Right z [] z from ident _)
 exact ⟨w,j.thenGo (f w)⟩
theorem mirrorW (m : Nat) (n : Digit)
 (h : Walk u p q B (mid (n.val+1) (X m n) ++ l) (mid (n.val+1) (X m n) ++ r)) :
 Walk u p q B (X m n ++ l) r := by
 rw [mid,List.append_assoc,List.append_assoc] at h
 have a := drain (n.val+1) h
 rw [X,List.append_assoc,List.append_assoc] at a
 have b := bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) (drain m a)))
 rw [X,List.append_assoc]
 exact Inject143.payGive n.val b
theorem clear (m : Nat) (n : Digit)
 (h : Walk u p q B (X m n ++ l) (ls n.val ++ (Indexed.os (m+4-n.val) ++ r))) :
 Walk u p q A l (Indexed.os 2 ++ r) := by
 have a := drain n.val h
 rw [X,List.append_assoc,show m+4-n.val = m+1+(1+(2-n.val)) by omega,
   osAdd,List.append_assoc] at a
 have aux (k : Nat) {s t : Wd} (v : Walk u p q A (ls k ++ s) (Indexed.os k ++ t)) : Walk u p q A s t := by
   induction k with
   | zero => exact v
   | succ k ih => exact ih (bo (al v))
 have b := aux m (bo a)
 rw [osAdd 1,List.append_assoc] at b
 have c := bo (al (see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) b)))
 have d := zeros n.val (takeA (i:=A) (w:=Indexed.os n.val) c)
 change Walk u p q A l (Indexed.os n.val ++ (Indexed.os (2-n.val) ++ r)) at d
 rw [← List.append_assoc,← osAdd,show n.val+(2-n.val)=2 by omega] at d
 exact d
theorem once (m : Nat) (n : Digit)
 (h : Walk u p q B l (tile m n ++ r)) : Walk u p q A l (Indexed.os 2 ++ r) := by
 rw [tile,List.cons_append,List.append_assoc] at h
 exact clear m n (mirrorW m n (takeB (i:=B) (w:=mid (n.val+1) (X m n)) h))
theorem twice (m : Nat) (n : Digit)
 (h : Walk u p q C l (tile m n ++ r)) : Walk u p q A (X m n ++ l) (Indexed.os 2 ++ r) :=
 once m n (mirrorW m n (see (i:=B) (w:=mid (n.val+1) (X m n)) h))
def stage (u p q : Term) (i : Nat) (l r : Wd) : Prop :=
 match i with
 | 0 => Walk u p q C l r
 | k+1 => Walk u p q B (ls (3*k+2) ++ g0::l) r
def M (d : Nat) := 3*d+2
variable {d : Nat}
theorem advance (i m : Nat) (n : Digit)
 (h : stage u p q (i+1) l (tile m n ++ r)) : stage u p q i l r := by
 have b := once m n h
 cases i with
 | zero => exact takeA (i:=C) (w:=[]) (bo (al (bo (al b))))
 | succ i =>
   rw [show 3*(i+1)+2=3*i+2+3 by omega] at b
   exact al (bo (al (bo (al b))))
theorem wrap (n : Digit) (h : stage u p q 0 l (tile (M d) n ++ r)) :
 stage u p q d (U n ++ l) r := by
 have b := twice (M d) n h
 rw [X,List.append_assoc] at b
 cases d with
 | zero => exact takeA (i:=C) (w:=[]) (bo (al (bo (al b))))
 | succ i =>
   rw [show M (i+1)=3*i+2+3 by unfold M; omega] at b
   exact al (bo (al (bo (al b))))
theorem skip (a : List Digit) (j m : Nat)
 (h : stage u p q (j+a.length) l (stream m a ++ r)) : stage u p q j l r := by
 induction a with
 | nil => exact h
 | cons n a ih =>
   rw [List.length_cons,← Nat.add_assoc,stream,List.flatMap_cons,List.append_assoc] at h
   exact ih (advance _ m n h)
theorem select (a : List Digit) (len : a.length=d+1) (k : Fin d)
 (h : stage u p q (k.val+1) l (stream (M d) a ++ r)) :
 stage u p q (k.val+1) (U a[k.val+1] ++ l) r := by
 have lt : k.val+1<a.length := by omega
 let s := a.take (k.val+1)
 let t := a.drop (k.val+2)
 have eq : a = s ++ a[k.val+1] :: t := by
   unfold s t
   rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
 have hs : s.length = k.val+1 := by simp [s]; omega
 have ht : k.val+1+t.length=d := by simp [t]; omega
 rw [eq,stream,List.flatMap_append,List.flatMap_cons,List.append_assoc,List.append_assoc] at h
 conv at h => arg 4; rw [← hs,← Nat.zero_add s.length]
 have j := wrap (d:=d) a[k.val+1] (skip s 0 (M d) h)
 exact skip t (k.val+1) (M d) (by rwa [ht])
#print axioms select
#print axioms write
abbrev Store (d : Nat) := Fin d → Nat
abbrev Update (d : Nat) := Fin d → Digit
def block (v : Update d) := (0 : Digit) :: List.ofFn v
def docs (vs : List (Update d)) := vs.flatMap block
def tapeV (vs : List (Update d)) := stream (M d) (docs vs)
def mem (vs : List (Update d)) := tapeV vs ++ Indexed.os (M d+2)
def Models (c : Store d) (vs : List (Update d)) :=
 ∀ (k : Fin d) {u p q : Term} {l : Wd},
 stage u p q (k.val+1) l (mem vs) →
 Walk u p q A l (Indexed.os (c k+1))
def initial (d : Nat) : Store d := fun k => M d - (3*k.val+2)
theorem init (d : Nat) : Models (initial d) [] := by
 intro k u p q l h
 have a : Walk u p q A (ls (3*k.val+2) ++ g0::l) (Indexed.os (M d+1)) := bo h
 have e : M d+1 = 3*k.val+2+(initial d k+1) := by unfold initial M; omega
 rw [e,osAdd] at a
 have aux (i : Nat) {s t : Wd} (v : Walk u p q A (ls i ++ s) (Indexed.os i ++ t)) :
   Walk u p q A s t := by
    induction i with
    | zero => exact v
    | succ i ih => exact ih (bo (al v))
 exact see (i:=A) (w:=[]) (takeA (i:=C) (w:=[]) (aux (3*k.val+2) a))
variable {c c' : Store d} {vs ws : List (Update d)} {v : Update d}
def Moves (c : Store d) (v : Update d) (c' : Store d) :=
 ∀ k, c k + (v k).val = c' k + 1
theorem update (h : Models c vs) (g : Moves c v c') : Models c' (v::vs) := by
 intro k u p q l a
 rw [mem,tapeV,docs,List.flatMap_cons,stream,List.flatMap_append,List.append_assoc] at a
 have len : (block v).length=d+1 := by simp [block]
 have b := select (block v) len k a
 have eq : (block v)[k.val+1] = v k := by simp [block]
 rw [eq] at b
 have z := h k b
 have t := zeros (v k).val (takeA (i:=A) (w:=Indexed.os (v k).val) (bo (al z)))
 rw [← g k,Nat.add_comm,osAdd]
 exact t
inductive Changes : Store d → List (Update d) → Store d → Prop where
 | nil (c : Store d) : Changes c [] c
 | cons {c b z : Store d} {v : Update d} {vs : List (Update d)} : Changes c vs b → Moves b v z → Changes c (v::vs) z
theorem applyAll (h : Models c vs) (g : Changes c ws c') : Models c' (ws++vs) := by
 induction g with
 | nil => exact h
 | cons _ e ih => exact update ih e
def pad (k : Fin d) := ls (3*k.val+2) ++ [g0,b0,b0]
def query (k : Fin d) := op B (pad k)
def live (p : Term) (vs : List (Update d)) (x : Term) := Right (cap p S) (mem vs) x
theorem read (k : Fin d) (h : Models c vs) (b : live p vs x) :
 ∃ z, Go (query k ⬝ x) x (if c k = 0 then rho p S z else t z) := by
 have f : Stored x [] x := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
 have a := execOp (i:=B) (w:=pad k) (show Go (query k ⬝ x) (query k) x from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) f b
 rw [List.append_nil,pad,List.append_assoc] at a
 have y := bl (bl (see (i:=B) (w:=[]) (takeB (i:=C) (w:=[]) (drain (3*k.val+2) a))))
 have e := bo (al (h k (l:=[b0,b0]) y))
 cases g : c k with
 | zero =>
   rw [g] at e
   obtain ⟨y,d1,l1,r1⟩ := al e
   obtain ⟨z,k1⟩ := bank p S 0 y
   exact ⟨z,((d1.thenGo ((show Via y (cap p S) from r1).rd y)).thenGo k1).thenGo (l1.extra _ _)⟩
 | succ j =>
   rw [g] at e
   obtain ⟨y,d1,l1,_⟩ := bo (al e)
   exact ⟨y,d1.thenGo (l1.normal y)⟩
#print axioms read
#print axioms init
#print axioms applyAll
def ink (ws : List (Update d)) := pen (M d) (docs ws)
theorem emit (ws : List (Update d)) (h : Next x p) (e : live p vs x) :
 ∃ z, Go (ink ws ⬝ x) p (t z) ∧ Next z p ∧ live p (ws++vs) z := by
 obtain ⟨z,g,b,a⟩ := write (M d) (docs ws)
    (show Go (ink ws ⬝ x) (ink ws) x from ⟨0,fun _ => ⟨_,rfl⟩⟩) (show Left p [] x from h) e
 refine ⟨z,g.thenGo (b z),b,?_⟩
 unfold live mem tapeV docs stream
 rw [List.flatMap_append,List.flatMap_append,List.append_assoc]
 exact a
open Rewind144 in
def line (k : Fin d) (ws : List (Update d)) (q : Term) :=
 Rewind144.frame (install (query k) (rows (ink ws))) q
def Saved (p : Term) (vs : List (Update d)) (x : Term) := Next x p ∧ live p vs x
open Rewind144 in
theorem testLine (k : Fin d) (ws : List (Update d)) (h : Saved p vs x) (g : Models c vs) :
 ∃ z n, 14 ≤ n ∧ Pre n (line k ws q ⬝ t x) (if c k=0 then p else q) (t z) ∧
 Saved p (if c k=0 then ws++vs else vs) z ∧ (c k ≠ 0 → z = x) := by
 let y := snap q x
 let key :=  K (ink ws) y
 have f : Pre 14 (Stride.line k ws q ⬝ t x) (query k) key := fun _ => ⟨_,rfl⟩
 have b : Stride.live p vs key := passR ((Preserve.kv _ _).chain (latest q x)) h.2
 obtain ⟨z,r⟩ := Stride.read k g b
 by_cases hn : c k ≠ 0
 · simp only [ite_eq_right hn] at r ⊢
   have e : Go (key ⬝ t z) (ink ws) (H y z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
   obtain ⟨j,l⟩ := Stride.safe (M d) (docs ws) y (H y z) (Preserve.hv _ _)
   have back : Go (H y z ⬝ t j) q (t x) := (ht y z j).thenGo ⟨6,rollback _ _ _⟩
   obtain ⟨m,s⟩ := ((r.thenGo e).thenGo l).thenGo back
   exact ⟨x,14+m,by omega,Preserve.timed f s,h,fun _ => rfl⟩
 · have hc := Classical.byContradiction hn
   simp only [ite_eq_left hc] at r ⊢
   let arg := s y ⬝ rho p S z
   have e : Go (key ⬝ rho p S z) (ink ws) arg := ⟨13,fun _ => ⟨_,rfl⟩⟩
   have va : Via arg y := ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,
       fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
   obtain ⟨j,l,t1,r1⟩ := Stride.emit ws (show Next arg p from fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩)
       (show Stride.live p vs arg from passR (va.chain (latest q x)) h.2)
   obtain ⟨m,s1⟩ := (r.thenGo e).thenGo l
   exact ⟨j,14+m,by omega,Preserve.timed f s1,⟨t1,r1⟩,by simp [hc]⟩
#print axioms testLine
end Stride
