import Follow
import ReturnLog
namespace Registers
open Head45 Head45.Term Return47 Routes60 Dir Indexed Callback
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
inductive Edit | incX | decX | incY | decY
open Edit
def cut := [give 7,g0,pay 6,b0]
def code : Edit → Wd
 | incX => [a0]
 | decX => cut ++ [a0]
 | incY => [pay 1]
 | decY => cut ++ [give 1]
def out : Edit → Wd
 | incY => [loan 1]
 | decY => [a0]
 | _ => []
def tape (w : List Edit) := w.reverse.flatMap code
def bills (w : List Edit) := w.flatMap out
inductive Run : List Edit → Nat → Nat → Prop
 | start : Run [] 0 0
 | ix : {w : List Edit} → Run w m n → Run (w++[incX]) (m+1) n
 | dx : {w : List Edit} → Run w (m+1) n → Run (w++[decX]) m n
 | iy : {w : List Edit} → Run w m n → Run (w++[incY]) m (n+1)
 | dy : {w : List Edit} → Run w m (n+1) → Run (w++[decY]) m n
variable {u p q x : Term} {l r : Wd} {m n : Nat} {w : List Edit}
theorem clear (a : At u p q A (cut ++ l) r) : At u p q A l r := by
  have j := loanB 6 (lb (payA 6 (ca (lg (giveA 7 a)))))
  exact ra (pair 6 j)
theorem two (a : At u p q B (ls 9 ++ l) (cut ++ r)) :
    At u p q B (ls 11 ++ l) r := by
  have h := rg (pair 7 (lb (giveB 7 a)))
  have j := retain (w:=os 7 ++ [loan 6]) (i:=A) h
  have f := left (w:=ls 6) (i:=B) (zerosL 7 j)
  have k := drainL 6 f
  exact rb (loanB 6 (lb (payB 6 (loanB 6 (lb (ra (pair 6 k)))))))
theorem emitOne (e : Edit) (a : At u p q A (code e ++ l) r) :
    At u p q A l (out e ++ r) := by
  cases e with
  | incX => exact la a
  | decX => exact la (clear a)
  | incY => exact payA 1 a
  | decY => exact giveA 1 (clear a)
theorem print (w : List Edit) (a : At u p q A (tape w ++ l) r) :
    At u p q A l (bills w ++ r) := by
  induction w generalizing l with
  | nil => exact a
  | cons e w ih =>
    simp only [tape,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc] at a
    rw [bills,List.flatMap_cons,List.append_assoc]
    exact emitOne e (ih a)
def pending (m : Nat) (l : Wd) := ls 9 ++ (ls m ++ l)
theorem split (m : Nat) (l : Wd) : pending (m+1) l = b0 :: pending m l := by
  rfl
theorem balance (h : Run w m n) (a : At u p q B (pending m l) (tape w ++ r)) :
    At u p q B (pending 0 l) r := by
  induction h with
  | start => exact a
  | ix h ih =>
    simp only [tape,List.reverse_append,List.reverse_singleton,List.cons_append,
      List.nil_append,List.flatMap_cons,List.append_assoc] at a
    rw [split] at a
    exact ih (lb (ra a))
  | dx h ih =>
    simp only [tape,List.reverse_append,List.reverse_singleton,List.cons_append,
      List.nil_append,List.flatMap_cons,List.append_assoc] at a
    rw [split] at ih
    exact ih (lb (ra (two a)))
  | iy h ih =>
    simp only [tape,List.reverse_append,List.reverse_singleton,List.cons_append,
      List.nil_append,List.flatMap_cons,List.append_assoc] at a
    exact ih (loanB 1 (lb (payB 1 a)))
  | dy h ih =>
    simp only [tape,List.reverse_append,List.reverse_singleton,List.cons_append,
      List.nil_append,List.flatMap_cons,List.append_assoc] at a
    exact ih (lb (ra (lb (giveB 1 (two a)))))
def Respond (u p q : Term) (l : Wd) := ∃ r, At u p q A l r
theorem fewer (i : Nat) (lt : i < 9)
    (a : At u p q B (ls i ++ l) (cut ++ r)) : Respond u p q l := by
  have b := giveB 7 a
  cases i with
  | zero => exact ⟨_,b⟩
  | succ i =>
    by_cases small : i < 7
    · have eq : os 7 = os i ++ a0 :: os (6-i) := by
        rw [show 7 = i + ((6-i)+1) by omega]
        exact addLs _ _ a0
      rw [eq,List.append_assoc] at b
      exact ⟨_,ra (pair i (lb b))⟩
    · have eq : i = 7 := by omega
      subst i
      have j := retain (w:=os 7 ++ [loan 6]) (i:=A) (rg (pair 7 (lb b)))
      exact ⟨_,ra (pair 6 (drainL 6 (left (w:=ls 6) (i:=B) (zerosL 7 j))))⟩
theorem live (h : Run w m n) (i : Nat) (lt : i < 9+m)
    (a : At u p q B (ls i ++ l) (tape w ++ (os 9 ++ r))) : Respond u p q l := by
  induction h generalizing i with
  | start =>
    have eq : os 9 = os i ++ a0 :: os (8-i) := by
      rw [show 9 = i + ((8-i)+1) by omega]
      exact addLs _ _ a0
    rw [eq,List.append_assoc] at a
    exact ⟨_,ra (pair i a)⟩
  | ix h ih =>
    simp [tape,code] at a
    cases i with
    | zero => exact ⟨_,ra a⟩
    | succ i => exact ih i (by omega) (lb (ra a))
  | dx h ih =>
    simp [tape,code] at a
    by_cases e : i < 9
    · exact fewer i e a
    obtain ⟨k,rfl⟩ : ∃ k, i = 9+k := ⟨i-9,by omega⟩
    rw [ls,addLs,List.append_assoc] at a
    have j := lb (ra (two a))
    apply ih (10+k) (by omega)
    rw [ls,addLs,List.append_assoc]; exact j
  | iy h ih =>
    simp [tape,code] at a
    cases i with
    | zero => exact ⟨_,payB 1 a⟩
    | succ i => exact ih (i+1) lt (loanB 1 (lb (payB 1 a)))
  | dy h ih =>
    simp [tape,code] at a
    by_cases e : i < 9
    · exact fewer i e a
    obtain ⟨k,rfl⟩ : ∃ k, i = 9+k := ⟨i-9,by omega⟩
    rw [ls,addLs,List.append_assoc] at a
    apply ih (9+k) lt
    rw [ls,addLs,List.append_assoc]; exact lb (ra (lb (giveB 1 (two a))))
theorem settleY (h : Run w m n) (a : Walk u p q B l (bills w ++ r)) :
    Walk u p q B (ls n ++ l) r := by
  induction h generalizing r with
  | start => exact a
  | ix h ih | dx h ih =>
    simp [bills,out] at a
    exact ih a
  | iy h ih =>
    simp [bills,out] at a
    exact takeB (i:=B) (w:=[]) (takeB (i:=B) (w:=[b0]) (ih a))
  | dy h ih =>
    simp [bills,out] at a
    exact takeA (i:=B) (w:=[]) (takeB (i:=A) (w:=[]) (ih a))
def base (g q : Term) := plain (cell (install pop (rows g)) S) q
def data (w : List Edit) (g q : Term) := cells (a0 :: (tape w ++ os 9)) (base g q)
def store (w : List Edit) (g h q : Term) := K h (data w g q)
def readX (p y : Term) := loan 10 ⬝ plain p y
def readY (y : Term) := emit ⬝ checkpoint y
variable {g j : Term}
theorem probeX (h : Run w m n) {v : Term} (fwd : Via v (data w g q)) (back : Next v p) :
    ∃ z, if m = 0 then Go (loan 10 ⬝ v) q (d z) else Go (loan 10 ⬝ v) p (t z) := by
  have b : Right q [] (base g q) := plainVia _ _
  have f := pushR (a0 :: (tape w ++ os 9)) b
  rw [List.append_nil] at f
  have a : Right q (a0 :: (tape w ++ os 9)) v :=
    passR fwd f
  have st := act (i:=B) (w:=ls 10) (u:=loan 10 ⬝ v)
    (show Go (loan 10 ⬝ v) (loan 10) v from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left p [] v from back) a
  rw [List.append_nil] at st
  have k := lb (ra (drainL 10 st))
  by_cases e : m = 0
  · subst m
    obtain ⟨z,l,_,r⟩ := pair 9 (balance (l:=[]) h (r:=os 9) k)
    exact ⟨z,l.thenGo (r.rd z)⟩
  · have eq : tape w ++ os 9 = tape w ++ (os 9 ++ []) := by simp
    rw [eq] at k
    obtain ⟨_,z,l,r,_⟩ := live h 9 (by omega) (l:=[]) (r:=[]) k
    exact ⟨z,by simp only [e, ↓reduceIte];exact l.thenGo (r z)⟩
theorem testX (h : Run w m n) (g j q p : Term) :
    let u := readX p (store w g j q)
    ∃ z, if m = 0 then Go u q (d z) else Go u p (t z) :=
  probeX h ((plainVia _ _).chain (Preserve.kv _ _)) (plainT _ _)
def neg (x y v : Term) := t (S ⬝ x) ⬝ msg y v
theorem testY (h : Run w m n) (g j q : Term) :
    let y := store w g j q
    ∃ z, Go (readY y) (if n = 0 then g else j) z ∧ Next z y ∧
      (n ≠ 0 → Via z (data w g q)) := by
  let y := store w g j q
  let u := readY y
  let k := install pop (rows g)
  let c := checkpoint y
  let tail := cells (tape w ++ os 9) (base g q)
  have st : Go u o (view tail (s c)) := by
    exact ⟨41,fun _ => ⟨_,rfl⟩⟩
  have b : Left (cell k S) [] (base g q) := plainT _ _
  have f := pushL (tape w ++ os 9) b
  rw [List.append_nil] at f
  have a : At u (cell k S) c A (tape w ++ os 9) [] :=
    ⟨_,st.thenGo (show Go (o ⬝ view tail (s c)) (view tail (s c)) (t (view tail (s c))) from
      ⟨3,fun _ => ⟨_,rfl⟩⟩),passL (fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩) f,
      show Via (view tail (s c)) c from ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,
      fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩⟩
  obtain ⟨z,i,bk,r⟩ := zerosL 9 (l:=[]) (print w a)
  let v := view S (t z)
  let d0 := K g v
  have call := (i.thenGo (bk z)).thenGo (show Go (cell k S ⬝ t z) d0 (d d0) from
    ⟨34,fun _ => ⟨_,rfl⟩⟩)
  have walk : Walk u d0 c B [] (bills w ++ []) := ⟨d0,call,
    show Follow d0 d0 from ⟨fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩,fun _ _ => ⟨0,fun _ => ⟨_,rfl⟩⟩⟩,
    passR (Preserve.kv _ _) (passR (viewVia _ _) r)⟩
  obtain ⟨a1,run1,lf,rt⟩ := settleY h walk
  have last := (run1.thenGo (rt.rd a1)).thenGo (show Go (c ⬝ d a1) a1 (msg y a1) from
    ⟨_,request _ _⟩)
  cases n with
  | zero =>
    exact ⟨resume y v a1,(last.thenGo (lf.extra y a1)).thenGo ⟨_,guard _ _ _ _⟩,
      fun _ => ⟨_,returnTo _ _ _ _⟩,fun e => False.elim (e rfl)⟩
  | succ n =>
    obtain ⟨x,bx,_⟩ := lf
    let arg := s (data w g q) ⬝ neg x y a1
    have j1 : Go (cell pop x ⬝ msg y a1) y (neg x y a1) := ⟨40,fun _ => ⟨_,rfl⟩⟩
    have j2 : Go (y ⬝ neg x y a1) j arg := ⟨16,fun _ => ⟨_,rfl⟩⟩
    exact ⟨arg,((last.thenGo (bx.extra y a1)).thenGo j1).thenGo j2,
      fun _ => ⟨14,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,
        fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩⟩
def checkX (p : Term) := install (loan 10) (rows p)
def both (w : List Edit) (g q p : Term) := readY (store w g (checkX p) q)
theorem joint (h : Run w m n) (g q p : Term) :
    ∃ z, Go (both w g q p) (if n = 0 then g else if m = 0 then q else p) z ∧
      (n ≠ 0 → m ≠ 0 → Via z (data w g q) ∧ Next z (store w g (checkX p) q)) := by
  obtain ⟨x,a,b,c⟩ := testY h g (checkX p) q
  by_cases e : n = 0
  · simp only [e, ↓reduceIte] at a
    exact ⟨x,by simp only [e, ↓reduceIte]; exact a,fun ne => False.elim (ne e)⟩
  simp only [e, ↓reduceIte] at a ⊢
  have b1 : Go (checkX p ⬝ x) (loan 10) (K p x) := ⟨6,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨z,k⟩ := probeX h ((Preserve.kv p _).chain (c e))
    (show Next (K p x) (K p x) from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
  by_cases d : m = 0
  · simp only [d, ↓reduceIte] at k ⊢
    exact ⟨_,(a.thenGo b1).thenGo k,by simp⟩
  simp only [d, ↓reduceIte] at k ⊢
  have b2 : Go (K p x ⬝ t z) p (Bank49.H x z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
  exact ⟨_,((a.thenGo b1).thenGo k).thenGo b2,
    fun _ _ => ⟨(Preserve.hv _ _).chain (c e),fun i => (Bank49.ht _ _ i).thenGo (b i)⟩⟩
#print axioms testX
#print axioms testY
#print axioms joint
end Registers
