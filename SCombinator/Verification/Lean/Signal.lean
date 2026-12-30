import Multi
namespace Signal
open Head45 Head45.Term Return47 Routes60 Indexed Dir
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def mark := op A [a0,b0]
def tag (b : Bool) := if b then mark else a0
def bank := [a0,give 3,b0,b0,b0]
def seqB (b : Bool) := [tag b,g0,a0,g0]
def H (b : Bool) := op B (ls 9 ++ [g0,b0,b0] ++ seqB b ++ bank)
def R (b : Bool) := a0::a0::H b::ls 8
variable {u p q : Term} {l r : Wd}
theorem markA (a : At u p q A (mark::l) r) : At u p q A l (b0::r) :=
  ra (lb (la (left (i:=A) (w:=[a0,b0]) a)))
theorem markB (a : At u p q B l (mark::r)) : At u p q A l (b0::r) :=
  ra (lb (la (rightStep (i:=A) (w:=[a0,b0]) a)))
theorem neutral (a : At u p q A (bank ++ l) r) : At u p q A l r :=
  ra (lb (ra (lb (ra (lb (giveA 3 (la a)))))))
theorem choose (b : Bool) (n : Nat)
    (a : At u p q A (seqB b ++ l) (a0::give n::r)) :
    At u p q A l (os (if b then n else 1) ++ give n::r) := by
  cases b
  · exact ca (lg (la (ca (lg (la a)))))
  · exact zerosL n (retain (i:=A) (w:=os n) (lg (la (ra (rb (cb (lg (markA a))))))))
theorem mirror (b : Bool)
    (a : At u p q B (ls 9 ++ l) (seqB b ++ bank ++ r)) :
    At u p q B l r := by
  have aux (h : At u p q B (ls 8 ++ l) (g0::a0::g0::bank ++ r)) :
      At u p q B l r := by
    have j := lb (ra (lb (ca (rg (lb (ra (lb (ca (rg h)))))))))
    exact drainL 3 (pair 3 (lb (giveB 3 j)))
  cases b
  · exact aux (lb (ra a))
  · exact aux (rb (lb (markB a)))
theorem retire (b : Bool)
    (a : At u p q A (b0::b0::b0::l) (R b ++ a0::give 3::r)) :
    At u p q A l (os (if b then 3 else 1) ++ give 3::r) := by
  have j := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB b ++ bank)
    (lb (ra (lb (ra (lb a)))))
  have f := drainL 8 (mirror b (l:=g0::b0::b0::seqB b ++ bank ++ l) (r:=ls 8 ++ a0::give 3::r)
    (rb (rb (cb (rg (drainL 9 j))))))
  have k := zerosL 3 (retain (i:=A) (w:=os 3) (lg (ra f)))
  exact neutral (choose b 3 (ra (lb (ra (lb k)))))
#print axioms retire
def enc : Bits → Wd
  | [] => []
  | false::w => a0::enc w
  | true::w => give 1::b0::enc w
def writer (w : Bits) := op A (enc w ++ [a0])
theorem idle (w : Bits) (a : At u p q A (enc w ++ l) r) : At u p q A l r := by
  induction w with
  | nil => exact a
  | cons b w ih =>
    cases b
    · exact ih (la a)
    · exact ih (ra (lb (giveA 1 a)))
theorem inject (w v : Bits) (h : enc w = enc v) : w = v := by
  induction w generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons b => cases b <;> contradiction
  | cons b w ih =>
    cases v with
    | nil => cases b <;> contradiction
    | cons c v =>
      cases b <;> cases c
      · exact congrArg (List.cons false) (ih _ (List.cons.inj h).2)
      · have e : a0 = give 1 := (List.cons.inj h).1
        cases e
      · have e : give 1 = a0 := (List.cons.inj h).1
        cases e
      · exact congrArg (List.cons true) (ih _ (List.cons.inj (List.cons.inj h).2).2)
theorem conditional (b : Bool) (w : Bits)
    (a : At u p q A (b0::b0::b0::l) (R b ++ os 4 ++ writer w::r)) :
    At u p q A l (enc (if b then w else []) ++ a0::writer w::r) := by
  have j := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB b ++ bank)
    (lb (ra (lb (ra (lb a)))))
  have f := drainL 8 (mirror b (l:=g0::b0::b0::seqB b ++ bank ++ l) (r:=ls 8 ++ os 4 ++ writer w::r)
    (rb (rb (cb (rg (drainL 9 j))))))
  have k := ra (lb (ra (lb (ca (lg (ra f))))))
  cases b
  · exact neutral (ca (lg (la (ca (lg (la k))))))
  · have m := retain (i:=A) (w:=enc w ++ [a0]) (lg (la (ra (rb (cb (lg (markA k)))))))
    rw [List.append_assoc,List.append_assoc] at m
    exact neutral (la (idle w m))
#print axioms conditional
#print axioms inject
def body := os 7 ++ bank ++ R true ++ os 4
def Q := op A body
def tape (b : Bool) := R b ++ os 4 ++ [Q]
theorem reproduce (a : At u p q A (body ++ l) (body ++ Q::r)) :
    At u p q A l (ls 3 ++ tape true ++ r) := by
  have v := la (la (neutral (zerosL 7 a)))
  have j := left (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB true ++ bank) v
  have f := mirror true (l:=g0::b0::b0::seqB true ++ bank ++ ls 8 ++ os 4 ++ l)
    (r:=body ++ Q::r) (by
      have m := rb (rb (cb (rg (drainL 9 j))))
      exact m)
  have k := ra (lb (ra (lb (ca (lg (ra f))))))
  have m := neutral (ca (lg (la (ra (rb (cb (lg (markA k))))))))
  have z := lb (ra (lb (ra (lb (ra (lb (ra (lb m))))))))
  exact zerosL 4 (ra (lb (ra (lb (ra (lb (giveB 3 z)))))))
theorem cycleStep (a : At u p q A (ls 3 ++ l) (tape true ++ r)) :
    At u p q A l (ls 3 ++ tape true ++ r) := by
  have j := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB true ++ bank)
    (lb (ra (lb (ra (lb a)))))
  have f := drainL 8 (mirror true (l:=g0::b0::b0::seqB true ++ bank ++ l) (r:=ls 8 ++ os 4 ++ Q::r)
    (rb (rb (cb (rg (drainL 9 j))))))
  have k := ra (lb (ra (lb (ca (lg (ra f))))))
  exact neutral (reproduce (retain (i:=A) (w:=body) (lg (la (ra (rb (cb (lg (markA k)))))))))
def ctrl := op B (ls 2)
def loop := Bank49.perm ctrl
def init (b : Bool) (tail : Term := S) := seed loop tail [] (tape b)
def Ready (x : Term) (tail : Term := S) := Next x loop ∧ Right tail (ls 3 ++ tape true) x
theorem turn {x tail : Term} (n : Nat) (f : Next x loop) (h : Right tail (ls n ++ tape true) x) :
    ∃ z m, Pre (3+m) (loop ⬝ t x) loop (t z) ∧ Ready z tail := by
  let v := Bank49.relay x
  have t0 : Pre 3 (loop ⬝ t x) ctrl v := fun _ => ⟨_,rfl⟩
  have a : Left loop [] v := fun j =>
    (show Go (v ⬝ t j) x (t j) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (f j)
  have b : Via v x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have d0 := act (i:=B) (w:=ls 2) (u:=ctrl ⬝ v) (x:=v)
    ⟨0,fun _ => ⟨_,rfl⟩⟩ a (passR b h)
  have e := drainL n (drainL 2 d0)
  have k := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB true ++ bank)
    (lb (ra (lb (ra e))))
  have g := drainL 8 (mirror true (l:=g0::b0::b0::seqB true ++ bank) (r:=ls 8 ++ os 4 ++ [Q])
    (rb (rb (cb (rg (drainL 9 k))))))
  have j := ra (lb (ra (lb (ca (lg (ra g))))))
  obtain ⟨z,go,back,data⟩ := neutral (l:=[]) (reproduce (r:=[]) (retain (i:=A) (w:=body)
    (lg (la (ra (rb (cb (lg (markA j)))))))))
  obtain ⟨m,pm⟩ := go.thenGo (back z)
  exact ⟨z,m,Preserve.timed t0 pm,back,data⟩
theorem autonomous (n : Nat) (tail : Term := S) :
    ∃ z m, 3*n ≤ m ∧ Pre m (init true tail) loop (t z) ∧ Ready z tail := by
  induction n with
  | zero =>
    obtain ⟨x,g,b,d0⟩ := start loop tail [] (tape true)
    obtain ⟨i,f⟩ := g.thenGo (b x)
    obtain ⟨z,m,h,j⟩ := turn (tail:=tail) (x:=x) 0 b d0
    exact ⟨z,i+(3+m),by omega,Preserve.timed f h,j⟩
  | succ n ih =>
    obtain ⟨x,i,r,f,b,d0⟩ := ih
    obtain ⟨z,m,h,j⟩ := turn (tail:=tail) 3 b d0
    exact ⟨z,i+(3+m),by omega,Preserve.timed f h,j⟩
theorem pureSeed : Indexed.pure (init true) = true := by decide
theorem detour {y : Term} (d : Multi.Reach (init true) y) (n : Nat) :
    ∃ z m xs w, 3*n ≤ m ∧ Pre m (init true) loop (t z) ∧ Ready z ∧
      Multi.Reach y w ∧ Multi.Reach (plug loop (t z::xs)) w := by
  obtain ⟨z,m,h,f,b⟩ := autonomous n
  obtain ⟨xs,k⟩ := f []
  have a := sound k
  rw [treeSp,treeSp] at a
  obtain ⟨w,r,s⟩ := Multi.join d (Multi.liftHead a)
  exact ⟨z,m,xs,w,h,f,b,r,s⟩
#print axioms autonomous
#print axioms pureSeed
#print axioms detour
end Signal
