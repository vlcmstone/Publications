import Bridge
namespace Archive
open Head45 Head45.Term Routes60 Dir Return47 Indexed Reflection Multi
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x : Term} {l r : Wd}
def enc : Bits → Bits
 | [] => []
 | b::w => true :: (if b then [true] else [false]) ++ enc w
theorem cat (v w : Bits) : enc (v++w) = enc v ++ enc w := by
  induction v <;> simp [enc, *,List.append_assoc]
theorem faithful (v w : Bits) : enc v = enc w ↔ v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp [enc]
  | cons b v ih =>
    cases w with
    | nil => simp [enc]
    | cons c w =>
      cases b <;> cases c <;> simp [enc,ih]
def block (v : Bits) := Cascade.raw (enc v)
def tape (v : Bits) := Branch.L (enc v)
theorem tapeCat (v w : Bits) : tape (v++w) = tape v ++ tape w := by
  simp [tape,cat,Branch.L]
theorem drain (v : Bits) (a : At u p q A (tape v ++ l) (give 2::r)) :
    At u p q A l (give 2::r) := by
  induction v with
  | nil => exact a
  | cons b v ih =>
    cases b
    · change At u p q A (g0::b0::b0::(tape v ++ l)) (give 2::r) at a
      have j := la (la (retain (i:=A) (w:=[a0,a0]) (lg a)))
      exact ih (ra (lb (ra (lb j))))
    · change At u p q A (g0::b0::g0::b0::(tape v ++ l)) (give 2::r) at a
      have j := la (la (retain (i:=A) (w:=[a0,a0]) (lg a)))
      exact ih (ra (lb (ca (lg (ra (lb j))))))
def Read (r : Wd) (v : Bits) := ∀ {u p q l s},
  At u p q B l (r++s) → At u p q B (tape v ++ l) s
theorem single (v : Bits) : Read [block v] v :=
  fun h => Cascade.onceB (enc v) h
theorem glue {a b : Wd} {v w : Bits} (x : Read a v) (y : Read b w) :
    Read (b++a) (v++w) := by
  intro u p q l s h
  rw [List.append_assoc] at h
  rw [tapeCat,List.append_assoc]
  exact x (y h)
def slot (b : Bool) (v : Bits) := Carry.fork b (block v) b0
theorem send (b : Bool) (v : Bits) : Read [slot b v] (if b then v else []) := by
  intro u p q l s h
  obtain ⟨z,g,fl,fr⟩ := Carry.chooseRight b (block v) b0 h
  cases b
  · exact act (i:=B) (w:=[]) g fl fr
  · exact Cascade.clear (enc v) (act (i:=B) (w:=tape v) g fl fr)
def program (k : Nat) (a : Nat → Bits) : Nat → Bits → Wd
 | _,[] => []
 | i,b::w => program k a ((i+1)%k) w ++ [slot b (a i)]
theorem sweep (k : Nat) (a : Nat → Bits) (i : Nat) (w : Bits) :
    Read (program k a i w) (Phase.out k a i w) := by
  induction w generalizing i with
  | nil => exact fun h => h
  | cons b w ih => exact glue (send b (a i)) (ih _)
def controller (v : Bits) := Bank49.perm (install pop (rows (Relay.post (enc v))))
def Ready (r : Wd) (v : Bits) (x : Term) :=
  Next x (controller v) ∧ Right S (r ++ [a0,give 2]) x
def loop (r : Wd) (v : Bits) :=
  Routes60.seed (controller v) S [] (r ++ [a0,give 2])
theorem cycle {s v : Bits} (rd : Read r s) (h : Ready r v x) :
    (∃ p, At (x ⬝ t x) p S A (tape s) [give 2]) ∧
    ∃ z n, 3 ≤ n ∧ Pre n (x ⬝ t x) z (t z) ∧ Ready (block v::r) v z := by
  let k := Relay.post (enc v)
  let y := Bank49.relay x
  let g := K k y
  have t1 : Pre 9 (controller v ⬝ t x) pop g := fun _ => ⟨_,rfl⟩
  have vy : Via y x :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have ny : Next y x := fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩
  have a : At (pop ⬝ g) g S B [] (r ++ [a0,give 2]) := by
    exact ⟨g,⟨25,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,
      passR (Preserve.kv k y) (passR vy h.2)⟩
  have b := ra (rd a)
  rw [List.append_nil] at b
  obtain ⟨i,hi⟩ := h.1 x
  have hx := Preserve.timed hi t1
  constructor
  · obtain ⟨w,⟨j,f⟩,d⟩ := b
    exact ⟨g,w,⟨_,Preserve.timed hx f⟩,d⟩
  · obtain ⟨w,c,f,_⟩ := drain (l:=[]) s (by simpa using b)
    have j : Go (g ⬝ t w) k (Bank49.H y w) := ⟨11,fun _ => ⟨_,rfl⟩⟩
    have d := (c.thenGo (f w)).thenGo j
    have fl : Left (controller v) [] (Bank49.H y w) :=
      fun z => ((Bank49.ht _ _ z).thenGo (ny z)).thenGo (h.1 z)
    have fr := passR (Preserve.hv y w) (passR vy h.2)
    let e := enc v
    have m := act (i:=A) (w:=Indexed.os (e.length+1) ++ [Cascade.raw e]) d fl fr
    simp only [List.append_assoc] at m
    obtain ⟨z,⟨l,u⟩,c1,c2⟩ := Relay.spend e
      (ra (Cascade.clear e (left (i:=B) (w:=Branch.L e) (zerosL (e.length+1) m))))
    exact ⟨z,i+9+l,by omega,Preserve.timed hx u,c1,c2⟩
def history (r : Wd) (v : Bits) : Nat → Wd
 | 0 => r
 | n+1 => block v :: history r v n
def copies (v : Bits) : Nat → Bits
 | 0 => []
 | n+1 => copies v n ++ v
theorem saved {s : Bits} (rd : Read r s) (v : Bits) (n : Nat) :
    Read (history r v n) (s ++ copies v n) := by
  induction n with
  | zero => rw [copies,List.append_nil];exact rd
  | succ n ih =>
    rw [copies,← List.append_assoc]
    exact glue ih (single v)
theorem forever {s : Bits} (rd : Read r s) (v : Bits) (n : Nat) :
    ∃ x j, 3*n ≤ j ∧ Pre j (loop r v) x (t x) ∧ Ready (history r v n) v x := by
  induction n with
  | zero =>
    obtain ⟨x,⟨j,g⟩,l,c⟩ := start (controller v) S [] (r ++ [a0,give 2])
    exact ⟨x,j,by omega,g,l,c⟩
  | succ n ih =>
    obtain ⟨x,j,h,g,c⟩ := ih
    obtain ⟨z,k,f,u,b⟩ := (cycle (saved rd v n) c).2
    exact ⟨z,j+k,by omega,Preserve.timed g u,b⟩
def input (k : Nat) (a : Nat → Bits) (i : Nat) (w s : Bits) := program k a i w ++ [block s]
theorem ordered (k : Nat) (a : Nat → Bits) (i : Nat) (w s v : Bits) (n : Nat) :
    ∃ p, At (loop (input k a i w s) v) p S A
      (tape ((s ++ Phase.out k a i w) ++ copies v n)) [give 2] := by
  have rd : Read (input k a i w s) (s ++ Phase.out k a i w) := glue (single s) (sweep k a i w)
  obtain ⟨x,j,_,g,c⟩ := forever rd v n
  obtain ⟨p,y,⟨t1,f⟩,b⟩ := (cycle (saved rd v n) c).1
  exact ⟨p,y,⟨_,Preserve.timed g f⟩,b⟩
open Rank in
theorem closed (k : Nat) (a : Nat → Bits) (i : Nat) (w s v : Bits) :
    Closed (loop (input k a i w s) v) := by
  have clear (v : Bits) : Clean (Branch.L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (Branch.ask b ++ Branch.L v)
      cases b <;> simp [Branch.ask,ih]
  have bc (s : Bits) : Closed (block s) := cleanOp B (clear _)
  have sc (b : Bool) (x : Bits) : Closed (slot b x) := by
    cases b <;> simp [slot,Carry.fork,install,plain,t,T,f0,n0,Closed,bc]
  have pc : Clean (program k a i w) := by
    induction w generalizing i <;> simp [program, *]
  have gc : Closed (give 2) := cleanOp A (clOs _)
  have cl : Clean (input k a i w s ++ [a0,give 2]) := by simp [input,pc,bc,gc]
  have y (l : Wd) (h : Clean l) : Closed (cells l S) := by
    induction l with
    | nil => trivial
    | cons g l ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have raw : Closed (Cascade.raw (enc v)) := bc _
  have post : Closed (Relay.post (enc v)) := cleanOp A (by simp [raw])
  have cc : Closed (controller v) := by
    simp [controller,Bank49.perm,delta,rows,pack,install,Head45.w,pop,n0,f0,Closed,post,T]
  simp [loop,Routes60.seed,plain,t,o,f0,Closed,cells,cc,y _ cl]
#print axioms ordered
#print axioms forever
#print axioms closed
end Archive
namespace Archive
open Head45 Head45.Term Routes60 Return47 Indexed Reflection Multi
set_option maxHeartbeats 6000000
theorem injective (v w : Bits) : tape v = tape w ↔ v=w := by
  have ne : g0 ≠ b0 := by intro h; cases h
  induction v generalizing w with
  | nil => cases w <;> simp [tape,enc,Branch.L,Branch.ask]
  | cons b v ih =>
    cases w with
    | nil => simp [tape,enc,Branch.L,Branch.ask]
    | cons c w =>
      have l := tapeCat [b] v
      have r := tapeCat [c] w
      simp only [List.singleton_append] at l r
      rw [l,r]
      have f : tape [false] = [g0,b0,b0] := rfl
      have t : tape [true] = [g0,b0,g0,b0] := rfl
      cases b <;> cases c <;> simp [t,f,ne,Ne.symm ne,ih]
theorem strictOrder (k : Nat) (a : Nat → Bits) (i : Nat) (hi : i<k) (w s v : Bits) (n : Nat) :
    ∃ p, At (loop (input k a i w s) v) p S Dir.A
      (tape ((Cursor.run (Strict.source a k) w.length (i,w++s)).2 ++ copies v n)) [give 2] := by
  rw [Phase.turn k a i hi]
  exact ordered k a i w s v n
theorem actualGap (v : Bits) :
    ¬ ∀ n : Nat, Phase.out 2 OrderTrace.a 0 [true,false] ++ copies v n =
      (Cursor.run (Strict.source OrderTrace.a 2) (2+n) (0,[true,false])).2 := by
  intro h
  have z := h 1
  change [true,true] ++ ([] ++ v) = [true,true,true] at z
  have e : v = [true] := by simpa using z
  subst v
  have g := h 2
  contradiction
#print axioms strictOrder
#print axioms injective
#print axioms actualGap
end Archive
