import Transfer
import Cursor
namespace Indexed
open Head45 Head45.Term Return47 Routes60 Dir
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
abbrev os (n : Nat) := List.replicate n a0
abbrev ls (n : Nat) := List.replicate n b0
def give (n : Nat) := op A (os n)
def loan (n : Nat) := op B (ls n)
def pay (n : Nat) := op A (os (n+1) ++ [loan n])
def tax := [give 1,g0,pay 8,give 11]
def receipt := os 11 ++ [loan 8,a0]
def remBit (b : Bool) := if b then a0 :: pay 4 :: os 2 else pay 4 :: os 3
def digit (b : Bool) := os 4 ++ remBit b
variable {u p q : Term} {l r : Wd}
theorem zerosL (n : Nat) (a : At u p q A (os n ++ l) r) : At u p q A l r := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih (la a)
theorem pair (n : Nat) (a : At u p q B (ls n ++ l) (os n ++ r)) :
    At u p q B l r := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih (lb (ra a))
theorem drainL (n : Nat) (a : At u p q B l (ls n ++ r)) : At u p q B l r := by
  induction n with
  | zero => exact a
  | succ _ ih => exact ih (rb a)
theorem loanB (n : Nat) (a : At u p q B l (loan n::r)) :
    At u p q B (ls n ++ l) r := drainL n (rightStep (w:=ls n) (i:=B) a)
theorem payBoth (n : Nat)
    (h : At u p q A ((os (n+1) ++ [loan n]) ++ l) ((os (n+1) ++ [loan n]) ++ r)) :
    At u p q A l (loan n::r) := by
  rw [List.append_assoc,List.append_assoc] at h
  have j := left (w:=ls n) (i:=B) (zerosL (n+1) h)
  have f : At u p q B (ls n ++ l) (os (n+1) ++ loan n::r) := drainL n j
  rw [show os (n+1) = os n ++ [a0] from List.replicate_succ',List.append_assoc] at f
  exact ra (pair n f)
theorem payA (n : Nat) (a : At u p q A (pay n::l) r) :
    At u p q A l (loan n::r) := payBoth n (left a)
theorem payB (n : Nat) (a : At u p q B l (pay n::r)) :
    At u p q A l (loan n::r) := payBoth n (rightStep a)
theorem giveA (n : Nat) (a : At u p q A (give n::l) r) : At u p q A l (os n ++ r) :=
  zerosL n (left (w:=os n) (i:=A) a)
theorem giveB (n : Nat) (a : At u p q B l (give n::r)) : At u p q A l (os n ++ r) :=
  zerosL n (rightStep (w:=os n) (i:=A) a)
theorem taxA (a : At u p q A (tax ++ l) r) : At u p q A l (receipt ++ r) :=
  giveA 11 (payA 8 (ca (lg (giveA 1 a))))
theorem digitA (b : Bool) (a : At u p q A (digit b ++ l) r) : At u p q A l (loan 4::r) := by
  cases b
  · exact zerosL 3 (payA 4 (zerosL 4 a))
  · exact zerosL 2 (payA 4 (zerosL 5 a))
theorem taxB (a : At u p q B (b0::b0::b0::l) (tax ++ r)) :
    At u p q B (b0::b0::b0::l) r := by
  have h := rg (lb (ra (lb (giveB 1 a))))
  have j := retain (w:=os 9 ++ [loan 8]) (i:=A) h
  have f := left (w:=ls 8) (i:=B) (zerosL 9 j)
  have k := drainL 8 f
  have m := loanB 8 (lb (payB 8 (loanB 8 (lb (ra (pair 8 k))))))
  exact pair 11 (lb (giveB 11 m))
theorem digitB (b : Bool) (a : At u p q B (ls 7 ++ l) (digit b ++ r)) :
    At u p q B (b0::b0::b0::l) r := by
  cases b
  · exact pair 3 (loanB 4 (lb (payB 4 (pair 4 a))))
  · exact pair 2 (loanB 4 (lb (payB 4 (pair 5 a))))
abbrev Events := List (Option Bool)
def token : Option Bool → Wd | none => tax | some b => digit b
def charge : Option Bool → Wd | none => receipt | some _ => [loan 4]
def program (es : Events) := es.reverse.flatMap token
def bill (es : Events) := es.flatMap charge
def history (es : Events) := es.filterMap id
def jobs (es : Events) := es.count none
def valid (es : Events) := ∀ a b, es = a ++ b → jobs a ≤ (history a).length
def amt (n : Nat) (l : Wd) := ls (24+4*n) ++ l
theorem printAll (es : Events) (a : At u p q A (program es ++ l) r) :
    At u p q A l (bill es ++ r) := by
  induction es generalizing l with
  | nil => exact a
  | cons c es ih =>
    simp only [program,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc] at a
    have h := ih a
    rw [bill,List.flatMap_cons,List.append_assoc]
    cases c
    · exact taxA h
    · exact digitA _ h
theorem addLs (m n : Nat) (x : Term) : List.replicate (m+n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
theorem debit (n : Nat) (a : At u p q B (amt (n+1) l) (receipt ++ r)) :
    At u p q B (amt n l) r := by
  let z := ls (4*n) ++ l
  have e : amt (n+1) l = ls 11 ++ (ls 17 ++ z) := by
    simp only [amt,z,ls,← List.append_assoc,← addLs]
    rw [show 24+4*(n+1)=11+(17+4*n) by omega]
  rw [e] at a
  have h := lb (ra (loanB 8 (pair 11 a)))
  show At u p q B (ls (24+4*n) ++ l) r
  unfold ls; rw [addLs,List.append_assoc]
  exact h
theorem credit (n : Nat) (a : At u p q B (amt n l) (loan 4::r)) :
    At u p q B (amt (n+1) l) r := by
  have e : amt (n+1) l = ls 4 ++ amt n l := by
    simp only [amt,ls,← List.append_assoc,← addLs]
    rw [show 24+4*(n+1)=4+(24+4*n) by omega]
  rw [e]; exact loanB 4 a
def ok (n : Nat) (es : Events) := ∀ a b, es = a ++ b → jobs a ≤ n + (history a).length
theorem settle (es : Events) (n : Nat) (h : ok n es)
    (a : At u p q B (amt n l) (bill es ++ r)) :
    At u p q B (amt (n+(history es).length-jobs es) l) r := by
  induction es generalizing n with
  | nil => simpa [history,jobs,bill] using a
  | cons c es ih =>
    rw [bill,List.flatMap_cons,List.append_assoc] at a
    cases c with
    | none =>
      have k := h [none] es rfl
      simp [jobs,history] at k
      cases n with
      | zero => omega
      | succ m =>
        have t : ok m es := by
          intro v w e
          have j := h (none::v) w (by simp [e])
          simp [jobs,history] at j ⊢; omega
        have j := ih m t (debit m a)
        simp only [history,jobs,List.filterMap_cons,id_eq,List.count_cons_self] at j ⊢
        rw [show m+1+(List.filterMap id es).length-(List.count none es+1) = m+(List.filterMap id es).length-List.count none es by omega];exact j
    | some b =>
      have t : ok (n+1) es := by
        intro v w e
        have j := h (some b::v) w (by simp [e])
        simp [jobs,history] at j ⊢; omega
      have j := ih (n+1) t (credit n a)
      simpa [jobs,history,Nat.add_assoc,Nat.add_comm 1] using j

def pending (n : Nat) (l : Wd) := ls (3+4*n) ++ l
theorem skip (es : Events) (n : Nat) (lt : n < (history es).length)
    (h : At u p q B (pending n l) (es.flatMap token ++ r)) :
    ∃ b z, (history es)[n]? = some b ∧ At u p q A l (remBit b ++ z) := by
  induction es generalizing n with
  | nil => simp [history] at lt
  | cons c es ih =>
    rw [List.flatMap_cons,List.append_assoc] at h
    cases c with
    | none =>
      have e : pending n l = ls 3 ++ (ls (4*n) ++ l) := by
        simp only [pending,ls,addLs 3,List.append_assoc]
      rw [e] at h
      have j : At u p q B (pending n l) (es.flatMap token ++ r) := by
        rw [e]; exact taxB h
      exact ih n lt j
    | some b =>
      cases n with
      | zero => exact ⟨b,_,rfl,ra (pair 3 h)⟩
      | succ n =>
        have e : pending (n+1) l = ls 7 ++ (ls (4*n) ++ l) := by
          simp only [pending,ls,← List.append_assoc,← addLs]
          rw [show 3+4*(n+1)=7+4*n by omega]
        rw [e] at h
        have j : At u p q B (pending n l) (es.flatMap token ++ r) := by
          unfold pending ls; rw [addLs 3,List.append_assoc]; exact digitB b h
        simp [history] at lt
        exact ih n lt j
def sep := op A (os 13 ++ [b0])
def code := ls 25 ++ [g0]
def storeAt (es : Events) (k : Term) := cells (sep :: (program es ++ code)) k
def rootAt (es : Events) (k : Term) := o ⬝ storeAt es k
def root (es : Events) := rootAt es S
theorem launch (es : Events) (k0 : Term) (h : valid es) :
    At (rootAt es k0) k0 k0 B (amt ((history es).length-jobs es) [g0])
      (os 12 ++ b0::sep::(program es ++ code)) := by
  let z := storeAt es k0
  have a : Left k0 [] k0 := fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩
  have f := pushL (sep::(program es ++ code)) a
  have j := pushR (sep::(program es ++ code)) (show Right k0 [] k0 from ident _)
  rw [List.append_nil] at f j
  have t : At (rootAt es k0) k0 k0 A (sep::(program es ++ code)) (sep::(program es ++ code)) :=
    ⟨z,⟨3,fun _ => ⟨_,rfl⟩⟩,f,j⟩
  have m := left (w:=os 13 ++ [b0]) (i:=A) t
  have v := ra (lb (zerosL 13 m))
  have g : At (rootAt es k0) k0 k0 B (amt 0 [g0])
      (bill es ++ (os 12 ++ b0::sep::(program es ++ code))) :=
    lb (printAll es v)
  have ok0 : ok 0 es := by simpa [ok,valid] using h
  simpa using settle es 0 ok0 g
theorem startRight (es : Events) (k0 : Term) (h : valid es) :
    At (rootAt es k0) k0 k0 A (ls (12+4*((history es).length-jobs es)) ++ [g0])
      (os 12 ++ b0::(program es ++ code)) := by
  have j := launch es k0 h
  unfold amt ls at j
  rw [show 24+4*((history es).length-jobs es) = 12+(12+4*((history es).length-jobs es)) by omega,
    addLs 12,List.append_assoc] at j
  have a := rightStep (w:=os 13 ++ [b0]) (i:=A) (rb (pair 12 j))
  exact ra (lb (zerosL 13 a))
def action : Option Bool → Term
 | none => b0
 | some false => pay 4
 | some true => a0
theorem indexed (es : Events) (k0 : Term) (h : valid es) :
    ∃ z, At (rootAt es k0) k0 k0 C [] (action ((history es)[jobs es]?) :: z) := by
  have f := startRight es k0 h
  have v := h es [] (by simp)
  have rev : history es.reverse = (history es).reverse := List.filterMap_reverse
  cases eq : (history es).length - jobs es with
  | zero =>
    rw [eq] at f
    rw [List.getElem?_eq_none (by omega)]
    exact ⟨_,lg (ra (pair 11 (lb f)))⟩
  | succ n =>
    rw [eq,show 12+4*(n+1)=1+(12+(3+4*n)) by omega] at f
    unfold ls at f
    rw [addLs 1,addLs 12,List.append_assoc,List.append_assoc] at f
    have j : At (rootAt es k0) k0 k0 B (pending n [g0]) (es.reverse.flatMap token ++ code) :=
      rb (pair 12 (lb f))
    obtain ⟨b,z,t,k⟩ := skip es.reverse n (by rw [rev,List.length_reverse];omega) j
    rw [rev,List.getElem?_reverse (by omega),show (history es).length-1-n=jobs es by omega] at t
    rw [t]
    cases b <;> exact ⟨_,lg k⟩
theorem dispatch (es : Events) (k0 : Term) (h : valid es) :
    ∃ x y, Go (rootAt es k0) (action ((history es)[jobs es]?)) (view y (e x)) := by
  obtain ⟨z,x,g,_,y,a,_⟩ := indexed es k0 h
  exact ⟨x,y,(g.thenGo (a.re x)).thenGo ⟨3,fun _ => ⟨_,rfl⟩⟩⟩
def pure : Term → Bool
 | S => true
 | atom _ => false
 | ap a b => pure a && pure b
theorem closed (es : Events) : pure (root es) = true := by
  have aux (w : Events) : pure (cells (w.flatMap token ++ code) S) = true := by
    induction w with
    | nil => decide
    | cons c w ih =>
      rw [List.flatMap_cons,List.append_assoc]
      have f (m : Wd) (z : Term) (hz : pure z = true) :
          pure (cells (m ++ (w.flatMap token ++ code)) S) = pure (cells m z) := by
        induction m with
        | nil => exact ih.trans hz.symm
        | cons a m i => simp only [List.cons_append,cells,cell,t,pure,i]
      rw [f _ S rfl]
      cases c with
      | none => decide
      | some b => cases b <;> decide
  simp only [root,rootAt,storeAt,cells,program,cell,t,pure,aux,Bool.and_true]
  decide
#print axioms dispatch
#print axioms closed
end Indexed
namespace Indexed
open Head45 Head45.Term Return47 Routes60 Cursor
def events (x : Word) : Log → Events
 | [] => x.map some
 | w::l => events x l ++ (none::w.map some)
theorem hist (x : Word) (l : Log) : history (events x l) = data x l := by
  induction l with
  | nil => simp [events,history,data,List.filterMap_map,Function.comp_def]
  | cons w l ih =>
    rw [events,grow,← ih]
    simp [history,List.filterMap_map,Function.comp_def]
theorem number (x : Word) (l : Log) : jobs (events x l) = l.length := by
  have f (w : Word) : jobs (w.map some) = 0 := by
    induction w with
    | nil => rfl
    | cons b w ih => simpa [jobs] using ih
  induction l with
  | nil => exact f x
  | cons w l ih =>
    have g := f w
    unfold jobs at *
    simp [events,List.count_append,ih,g]
theorem appendOK (es : Events) (c : Option Bool) (h : valid es)
   (v : jobs (es++[c]) ≤ (history (es++[c])).length) : valid (es++[c]) := by
  intro a b eq
  have k := congrArg List.reverse eq
  rw [List.reverse_append,List.reverse_append] at k
  cases g : b.reverse with
  | nil =>
    have j : b = [] := by simpa using congrArg List.reverse g
    simp [j] at eq
    rw [← eq]; exact v
  | cons d r =>
    rw [g] at k
    have e : es.reverse = r ++ a.reverse := by simpa using (congrArg List.tail k)
    exact h a r.reverse (by simpa using congrArg List.reverse e)
theorem addData (es : Events) (w : Word) (h : valid es) :
    valid (es ++ w.map some) := by
  induction w generalizing es with
  | nil => simpa using h
  | cons b w ih =>
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    apply ih
    apply appendOK _ _ h
    have j := h es [] (by simp)
    simp [history,jobs] at j ⊢
    omega
theorem legal (a : Nat → Word) (x : Word) (n : Nat) :
    valid (events x (run (Cursor.push a x) n [])) := by
  induction n with
  | zero => exact addData [] x (by simp [valid,jobs,history])
  | succ n ih =>
    let l := run (Cursor.push a x) n []
    change valid (events x (Cursor.push a x l))
    unfold Cursor.push
    cases e : (queue x l).head? with
    | none => exact ih
    | some b =>
      rw [events,← List.singleton_append,← List.append_assoc]
      apply addData
      apply appendOK _ _ ih
      rw [address] at e
      obtain ⟨k,_⟩ := List.getElem?_eq_some_iff.mp e
      have j := hist x l
      have g := number x l
      unfold history at j
      unfold jobs at g
      change valid (events x l) at ih
      change jobs (events x l ++ [none]) ≤ (history (events x l ++ [none])).length
      simp [history,jobs,j,g]; omega
theorem readAt (a : Nat → Word) (x : Word) (n : Nat) :
    let es := events x (run (Cursor.push a x) n [])
    pure (root es) = true ∧
    ∃ v y, Go (root es) (action (run (tick a) n (0,x)).2.head?) (view y (e v)) := by
  refine ⟨closed _,?_⟩
  have f := dispatch _ S (legal a x n)
  rw [hist,number,← address] at f
  rw [← (allSteps a x n).1]
  exact f
#print axioms readAt
end Indexed
namespace Indexed
open Head45 Head45.Term Return47 Routes60
def body (es : Events) (k : Term) := cells (program es ++ code) k
def add (w : Cursor.Word) := make (sep :: program (none :: w.map some)) o
theorem graft (es : Events) (w : Cursor.Word) (k : Term)
    (h : valid (es ++ (none::w.map some))) :
    ∃ x y, Go (add w ⬝ body es k)
      (action ((history (es ++ (none::w.map some)))[jobs es + 1]?)) (view y (e x)) := by
  let f := none::w.map some
  have eq (m n : Wd) : cells (m++n) k = cells m (cells n k) := by
    induction m with
    | nil => rfl
    | cons a m ih => rw [List.cons_append,cells,ih];rfl
  have prep : Go (add w ⬝ body es k) o (storeAt (es++f) k) := by
    have a : program (es++f) = program f ++ program es := by
      simp only [program,List.reverse_append,List.flatMap_append]
    rw [storeAt,a,List.append_assoc,cells,eq (program f)]
    exact fold _ _ _
  have jd : jobs (es++f) = jobs es + 1 := by
    have z := number [] [w]
    simp [events,jobs] at z
    simp [jobs,f,z]
  obtain ⟨x,y,r⟩ := dispatch (es++f) k h
  rw [jd] at r
  exact ⟨x,y,prep.thenGo r⟩
#print axioms graft
end Indexed
namespace Indexed
open Head45 Head45.Term Return47 Routes60 Dir
def tag (b : Bool) := if b then a0 else loan 4
theorem reenter (es : Events) (k : Term) (h : valid es) (b : Bool)
    (read : (history es)[jobs es]? = some b) :
    ∃ x z, Go (rootAt es k) k (t x) ∧ Right k (tag b::z) x := by
  obtain ⟨z,j⟩ := indexed es k h
  rw [read] at j
  cases b with
  | true =>
    obtain ⟨x,g,d,v⟩ := ca j
    exact ⟨x,z,g.thenGo (d x),v⟩
  | false =>
    have a := retain (w:=os 5 ++ [loan 4]) (i:=A) j
    have m := left (w:=ls 4) (i:=B) (zerosL 5 a)
    obtain ⟨x,g,d,v⟩ := ra (pair 4 (rb (rb (rb (rb m)))))
    exact ⟨x,pay 4::z,g.thenGo (d x),v⟩
#print axioms reenter
end Indexed
