import Cursor138
namespace Cross139
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
def ask (p : Term) := Head45.w ⬝ (S ⬝ n0 ⬝ p)
def fire := install (S ⬝ f0 ⬝ Head45.w) [S ⬝ n0]
def fresh (x : Term) := S ⬝ f0 ⬝ t x
def arm := S ⬝ (S ⬝ fire) ⬝ (S ⬝ f0)
def link (v y : Term) := s y ⬝ v
def mix (x y : Term) := link (t y) (f0 ⬝ t x)
def receive (h y : Term) := S ⬝ (S ⬝ h) ⬝ s y
def build (cmd h x : Term) := install cmd [S ⬝ S,S,S ⬝ (S ⬝ h),S ⬝ S,s (f0 ⬝ t x)]
theorem launch (cmd h x y : Term) :
 Pre 10 (build cmd h x ⬝ y) cmd (mix x (receive h y)) := fun _ => ⟨_,rfl⟩
theorem issue (x : Term) : Pre 23 (fire ⬝ x) x (ask x) := fun _ => ⟨_,rfl⟩
-- Residual from Fifth (7aca959), translated to the shared head semantics.
def inc (x : Term) :=
 let v0 := S ⬝ a0
 let v1 := S ⬝ v0
 let v2 := S ⬝ v1
 let v3 := S ⬝ b0
 let v4 := S ⬝ v3
 let v5 := S ⬝ v4
 let v6 := S ⬝ (give 1)
 let v7 := S ⬝ v6
 let v8 := S ⬝ v7
 let v9 := S ⬝ (wire 2 [give 1])
 let v10 := S ⬝ v9
 let v11 := S ⬝ v10
 let v12 := S ⬝ x
 let v13 := (S ⬝ S) ⬝ v12
 let v14 := v5 ⬝ v13
 let v15 := S ⬝ v14
 let v16 := (S ⬝ S) ⬝ v15
 let v17 := v11 ⬝ v16
 let v18 := S ⬝ v17
 let v19 := (S ⬝ S) ⬝ v18
 let v20 := v2 ⬝ v19
 let v21 := (S ⬝ S) ⬝ v20
 let v22 := v19 ⬝ v21
 let v23 := v21 ⬝ v22
 let v24 := (S ⬝ S) ⬝ v23
 let v25 := v16 ⬝ v24
 let v26 := v24 ⬝ v25
 let v27 := S ⬝ v26
 let v28 := (S ⬝ S) ⬝ v27
 let v29 := v8 ⬝ v28
 let v30 := S ⬝ v29
 let v31 := (S ⬝ S) ⬝ v30
 let v32 := v5 ⬝ v31
 let v33 := S ⬝ v32
 let v34 := (S ⬝ S) ⬝ v33
 let v35 := v5 ⬝ v34
 let v36 := Head45.w ⬝ v35
 let v37 := S ⬝ v36
 let v38 := v34 ⬝ v37
 let v39 := v37 ⬝ v38
 let v40 := Head45.w ⬝ v39
 let v41 := S ⬝ v40
 let v42 := v31 ⬝ v41
 let v43 := v41 ⬝ v42
 let v44 := Head45.w ⬝ v43
 let v45 := S ⬝ v44
 let v46 := v28 ⬝ v45
 let v47 := v45 ⬝ v46
 let v48 := S ⬝ v47
 let v49 := (S ⬝ S) ⬝ v48
 let v50 := v2 ⬝ v49
 let v51 := (S ⬝ S) ⬝ v50
 let v52 := v49 ⬝ v51
 let v53 := v51 ⬝ v52
 let v54 := (S ⬝ S) ⬝ v53
 let v55 := v34 ⬝ v54
 let v56 := v54 ⬝ v55
 let v57 := Head45.w ⬝ v56
 let v58 := S ⬝ v57
 let v59 := v49 ⬝ v58
 let v60 := v58 ⬝ v59
 let v61 := (S ⬝ S) ⬝ v60
 let v62 := v31 ⬝ v61
 let v63 := v61 ⬝ v62
 let v64 := Head45.w ⬝ v63
 let v65 := S ⬝ v64
 let v66 := v19 ⬝ v65
 let v67 := v65 ⬝ v66
 let v68 := (S ⬝ S) ⬝ v67
 let v69 := v28 ⬝ v68
 let v70 := v68 ⬝ v69
 let v71 := S ⬝ v70
 let v72 := (S ⬝ S) ⬝ v71
 let v73 := v2 ⬝ v72
 let v74 := (S ⬝ S) ⬝ v73
 let v75 := v72 ⬝ v74
 let v76 := v74 ⬝ v75
 let v77 := (S ⬝ S) ⬝ v76
 let v78 := v13 ⬝ v77
 let v79 := v77 ⬝ v78
 let v80 := Head45.w ⬝ v79
 let v81 := S ⬝ v80
 let v82 := v72 ⬝ v81
 let v83 := v81 ⬝ v82
 v83

theorem credit (x : Term) : Pre 530 (writer 1 true ⬝ x) x (t (inc x)) := fun _ => ⟨_,rfl⟩
variable {x y p q : Term} {r : Wd}
theorem keep (h : Right q r x) : Right q (entry 1 true ++ r) (inc x) := by
 refine ⟨cell b0 x,?_,x,ident _,h⟩
 exact ⟨fun _ => ⟨47,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨44,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨41,fun _ => ⟨_,rfl⟩⟩⟩
theorem into (v y : Term) : Next (link v y) v ∧ Via (link v y) y :=
 ⟨fun _ => ⟨5,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
theorem mixVia (x y : Term) : Via (mix x y) x :=
 ⟨fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩⟩
theorem freshVia (x : Term) : Via (fresh x) x :=
 ⟨fun _ => ⟨21,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩⟩
def updated (x h y : Term) := fresh (inc (mix x (receive h y)))
def boot (x h y : Term) := build (writer 1 true) h x ⬝ y
theorem cross (h : Term) (hx : Next x arm) (hy : Right p r x) (y : Term) :
 Go (boot x h y) h (link (ask (updated x h y)) y) ∧
 Right p (entry 1 true ++ r) (updated x h y) := by
 let m := mix x (receive h y)
 let z := inc m
 let v := fresh z
 have a : Go (m ⬝ t z) x (t z) := ⟨18,fun _ => ⟨_,rfl⟩⟩
 have b : Go (arm ⬝ t z) fire v := ⟨2,fun _ => ⟨_,rfl⟩⟩
 have c : Go (v ⬝ ask v) z (ask v) := ⟨37,fun _ => ⟨_,rfl⟩⟩
 have d : Go (z ⬝ ask v) m (ask v) := ⟨20,fun _ => ⟨_,rfl⟩⟩
 have e : Go (m ⬝ ask v) (receive h y) (ask v) := ⟨37,fun _ => ⟨_,rfl⟩⟩
 have j : Go (receive h y ⬝ ask v) h (link (ask v) y) := ⟨2,fun _ => ⟨_,rfl⟩⟩
 have k : Go (boot x h y) (writer 1 true) m := ⟨10,launch _ _ _ _⟩
 exact ⟨((((((((k.thenGo ⟨530,credit m⟩).thenGo a).thenGo (hx z)).thenGo b).thenGo
   ⟨23,issue v⟩).thenGo c).thenGo d).thenGo e) |>.thenGo j,
   passR (freshVia _) (keep (passR (mixVia _ _) hy))⟩
def store (p : Term) (a : Bits) := cells (data a) (cap p S)
theorem stored (p : Term) (a : Bits) : Right (cap p S) (data a) (store p a) := by
 simpa [store] using pushR (data a) (show Right (cap p S) [] (cap p S) from ident _)
def first (p : Term) (a : Bits) := plain arm (store p a)
def seed2 (p q : Term) (a b : Bits) (f : Act) :=
 boot (first p a) (Split134.instr f) (store q b)
def live (p q : Term) (a b : Bits) (f : Act) :=
 updated (first p a) (Split134.instr f) (store q b)
theorem transaction (p q : Term) (a b : Bits) (f : Act) :
 let v := live p q a b f
 let k := Split134.dest (ask v) q b
 Right (cap p S) (data (a ++ [true])) v ∧
 ∃ z, Go (seed2 p q a b f) k (t z) ∧ Split134.State k q (RestoreLog.next f b) z := by
 obtain ⟨g,u⟩ := cross (Split134.instr f) (x:=first p a) (fun _ => plainT _ _ _)
   (passR (plainVia _ _) (stored p a)) (store q b)
 have j := into (ask (live p q a b f)) (store q b)
 obtain ⟨z,n,_,e,h⟩ := Split134.commit f (show Split134.State (ask (live p q a b f)) q b _
   from ⟨j.1,passR j.2 (stored q b)⟩)
 refine ⟨?_,z,g.thenGo ⟨n,e⟩,h⟩
 rw [data,RestoreLog.cat,List.append_assoc]
 exact u
#print axioms issue
#print axioms cross
#print axioms transaction
end Cross139

namespace Edit139
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog Cursor138
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {u p q x : Term} {l r hist : Wd} {n : Nat} {w : Bits}
def ink (b : Bool) := if b then op A [a0,RestoreLog.P] else give 4
def code (b : Bool) := steps 1 ++ [ink b]
def put (b : Bool) := wire 5 (code b) :: ls 4
def write (b : Bool) := sender 4 5 4 (code b)
theorem mir (b : Bool) : Mirror 5 [ink b] := by
 cases b
 · exact Wire.giveMirror 4
 · intro u p q l r h
   have e := la (left (i:=A) (w:=[a0]) (la (rightStep (i:=A) (w:=[a0,RestoreLog.P]) h)))
   exact lb (ra (lb (la (rightStep (i:=A) (w:=[a0]) (lb (ra (lb (ra (lb e)))))))))
theorem payInk (b : Bool) : Wire.Pay 4 0 [ink b] := by
 cases b
 · exact Wire.givePay 4
 · intro u p q l r h
   have e := la (left (i:=A) (w:=[a0]) (la (left (i:=A) (w:=[a0,RestoreLog.P]) h)))
   exact ra (lb (la (rightStep (i:=A) (w:=[a0]) (lb (ra (lb (ra (lb e))))))))
theorem payCode (b : Bool) : Wire.Pay 4 4 (code b) := by
 intro u p q l r h
 exact payInk b (Cursor138.pay 1 (l:=ink b :: (ls 4 ++ l)) h)
theorem mirCode (b : Bool) : Mirror 5 (code b) := mirrorCat (mirror 1) (mir b)
theorem fetch (b : Bool) (a : Walk u p q B l (put b ++ r)) :
 Walk u p q B (code b ++ l) r := by
 have j := takeB (i:=B) (w:=mid 5 (code b)) (r:=ls 4 ++ r) a
 simp only [mid,code,List.append_assoc,List.singleton_append] at j
 have k := clean 1 (drain 5 j)
 cases b
 · exact drain 4 (pairW 4 (al (zeros 4 (takeB (i:=A) (w:=Indexed.os 4) k))))
 · have e := ao (takeA (i:=A) (w:=[a0]) (ao (takeB (i:=A) (w:=[a0,RestoreLog.P]) k)))
   exact drain 4 (al (bo (al (ao (takeB (i:=A) (w:=[a0]) (al (bo (al (bo (al e))))))))))
theorem rewrite (b : Bool) (w : Bits) (a : Walk u p q A (code b ++ l) (tail w)) :
 Walk u p q A l (tail (b :: w.drop 1)) := by
 have j := move 1 w false (l:=ink b :: l) a
 simp only [tail,List.flatMap_cons,List.append_assoc]
 cases b
 · exact zeros 4 (takeA (i:=A) (w:=Indexed.os 4) j)
 · exact ao (takeA (i:=A) (w:=[a0]) (ao (takeA (i:=A) (w:=[a0,RestoreLog.P]) j)))
theorem edit (i : Nat) (b : Bool) (a : Go u (write b) x) (h : Live p w i hist x) :
 ∃ z, Go u p (t z) ∧ Live p (b :: (w.drop i).drop 1) 0 (put b ++ hist) z := by
 obtain ⟨l1,k,s⟩ := h
 obtain ⟨z,g,c,d⟩ := Wire.write (mirCode b) (payCode b) a (show Left p [] x from l1) k
 exact ⟨z,g.thenGo (c z),c,d,fun h => rewrite b (w.drop i) (move i w false (s (fetch b h)))⟩
def out (b : Bool) := if b then pen 1 else write true
def recd (b : Bool) := if b then [wire 0 (steps 1)] else put true
def update (w : Bits) := if bit w then w.drop 1 else true :: w.drop 1
theorem actNow (b : Bool) (a : Go u (out b) x) (h : Live p w 0 hist x) :
 ∃ z, Go u p (t z) ∧ Live p (if b then w.drop 1 else true :: w.drop 1) 0 (recd b ++ hist) z := by
 cases b
 · exact edit 0 true a h
 · obtain ⟨z,g,c,r,s⟩ := emit 1 a h
   exact ⟨z,g,c,r,fun j => move 1 w false (s j)⟩
def opNow (n : Nat) := Feedback.branch (scan n) (write true) (pen 1)
def motor (n : Nat) := perm (opNow n)
def seedE (n : Nat) (w : Bits) := Routes60.seed (motor n) (cap (motor n) S) [] (mem w)
theorem commitE (h : Live p w 0 hist x) (le : w.length ≤ n) :
 ∃ z k, 12 ≤ k ∧ Pre k (opNow n ⬝ x) p (t z) ∧ Live p (update w) 0 (recd (bit w) ++ hist) z := by
 obtain ⟨z,k⟩ := test (logVia h.2 (Feedback.via (write true) (pen 1) _)) le
 rw [List.drop_zero,show (if bit w then t z else rho p S z) = (if !bit w then rho p S z else t z) by
   cases bit w <;> rfl] at k
 have sa : Feedback.Safe (write true) x := Wire.safe (mirCode true) (payCode true) _
 obtain ⟨y,j,g,d,l1,v⟩ := Feedback.timedChoice (scan n) (write true)
   (pen 1) x p S z (!bit w) h.1 k sa
 rw [show (if !bit w then write true else pen 1) = out (bit w) by cases bit w <;> rfl] at d
 obtain ⟨a,⟨m,e⟩,s⟩ := actNow (bit w) (show Go (out (bit w) ⬝ y) (out (bit w)) y from ⟨0,fun _ => ⟨_,rfl⟩⟩)
   (show Live p w 0 hist y from ⟨l1,logVia h.2 v⟩)
 exact ⟨a,j+m,by omega,Preserve.timed d e,s⟩
def tapeE (w : Bits) : Nat → Bits
 | 0 => w
 | j+1 => update (tapeE w j)
def history (w : Bits) : Nat → Wd
 | 0 => mem w
 | j+1 => recd (bit (tapeE w j)) ++ history w j
theorem foreverE (le : w.length ≤ n) (pos : 1 ≤ n) (j : Nat) :
 ∃ z k, 15*j ≤ k ∧ Pre k (seedE n w) (motor n) (t z) ∧
   Live (motor n) (tapeE w j) 0 (history w j) z ∧ (tapeE w j).length ≤ n := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start (motor n) (cap (motor n) S) [] (mem w)
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨x,i,by simp,e,⟨k,r,fun a => bo a⟩,le⟩
 | succ j ih =>
   obtain ⟨x,i,h,d,r,l⟩ := ih
   have b : Live (motor n) (tapeE w j) 0 (history w j) (relay x) :=
    ⟨fun v => (show Go (relay x ⬝ t v) x (t v) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (r.1 v),
     logVia r.2 ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
     fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩⟩
   obtain ⟨z,k,g,c,s⟩ := commitE b l
   have e := Preserve.timed (show Pre 3 (motor n ⬝ t x) (opNow n) (relay x)
     from fun _ => ⟨_,rfl⟩) c
   refine ⟨z,i+(3+k),by omega,Preserve.timed d e,s,?_⟩
   rw [tapeE,update]; split <;> simp only [List.length_drop,List.length_cons] <;> omega
#print axioms edit
#print axioms foreverE
def fuel : Bits → Nat
 | [] => 0
 | false::r => fuel r + 2
 | true::r => fuel r + 1
theorem offset (b : Bool) (w : Bits) (j : Nat) :
 tapeE (b::w) (j + (if b then 1 else 2)) = tapeE w j := by
 induction j with
 | zero => cases b <;> rfl
 | succ j ih => rw [Nat.succ_add,tapeE,ih,tapeE]
theorem after (w : Bits) (j : Nat) :
 tapeE w (j + fuel w) = tapeE [] j := by
 induction w with
 | nil => rfl
 | cons b w ih =>
   have e := offset b w (j + fuel w)
   rw [ih] at e
   cases b <;> simpa [fuel,Nat.add_assoc] using e
theorem periodic (w : Bits) (j : Nat) :
 tapeE w (2*j + fuel w) = [] ∧ tapeE w (2*j+1 + fuel w) = [true] := by
 rw [after,after]
 have e : tapeE [] (2*j) = [] := by
   induction j with
   | zero => rfl
   | succ j ih => rw [Nat.mul_succ,tapeE,tapeE,ih]; rfl
 exact ⟨e,by rw [tapeE,e]; rfl⟩
#print axioms periodic
end Edit139
namespace Cross139
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
theorem bridgeBack (x y v : Term) :
 Pre 30 (link (ask x) y ⬝ t (Head45.w ⬝ v)) x (t (Head45.w ⬝ v)) :=
 fun _ => ⟨_,rfl⟩
theorem fifthBack (x y v : Term) :
 Pre 33 (link (ask x) y ⬝ ask v) x (ask v) :=
 fun _ => ⟨_,rfl⟩
theorem probeX (p q : Term) (a b : Bits) (f : Act) :
 ∃ z, Go (loan 3 ⬝ Feedback.guard (output f true) (output f false) (live p q a b f))
    (Feedback.guard (output f true) (output f false) (live p q a b f)) (t z) := by
 obtain ⟨z,h⟩ := Split134.test (f:=f) (transaction p q a b f).1
 have e : bit (a ++ [true]) = false := by simp [bit,RestoreLog.val,List.foldl_append,change]
 rw [e] at h
 exact ⟨z,h⟩
#print axioms bridgeBack
#print axioms fifthBack
#print axioms probeX
end Cross139
namespace Edit139
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog Cursor138
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
-- The cursor's old address can be arbitrarily large, independently of n.
theorem readAfter {p x : Term} {w : Bits} {hist : Wd} {i n : Nat}
 (b : Bool) (h : Live p w i hist x) (le : (w.drop (i+1)).length + 1 ≤ n) :
 ∃ z, Go (write b ⬝ x) p (t z) ∧
   Live p (b :: w.drop (i+1)) 0 (put b ++ hist) z ∧
   ∃ v, Go (scan n ⬝ z) z (if b then t v else rho p S v) := by
 obtain ⟨z,g,s⟩ := edit i b (show Go (write b ⬝ x) (write b) x from
   ⟨0,fun j => ⟨j,rfl⟩⟩) h
 rw [List.drop_drop] at s
 exact ⟨z,g,s,test s.2 le⟩
#print axioms readAfter
end Edit139
namespace Cross139
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
theorem exactTime (p h y : Term) (a : Bits) :
 Pre 686 (boot (first p a) h y) h (link (ask (updated (first p a) h y)) y) :=
 fun _ => ⟨_,rfl⟩
#print axioms exactTime
end Cross139
