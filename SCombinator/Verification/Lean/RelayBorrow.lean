import Pure

/- Logical Y,Q,X fragment. R,L are unchanged throughout this subroutine.
   X and Y are stored in top-first order. No canonical form condition on Q. -/
namespace Relay.Search
abbrev Bits := List Bool
inductive Phase where
  | dec | clear | undo | skip | sb | flush | choose
open Relay.Search.Phase
structure State where
  pc : Phase
  y : Bits
  q : Bits
  x : Bits
def state (p : Phase) (y q x : Bits) : State := ⟨p,y,q,x⟩
def fence (l : Bits) : Prop := l.head? ≠ some false

def next : State → Option (Nat × State)
  | ⟨.dec,y,false::q,x⟩ => some (11,state .dec (false::y) q x)
  | ⟨.dec,y,true::q,x⟩ => some (12,state .clear y q x)
  | ⟨.dec,y,[],x⟩ => some (10,state .flush y [] x)
  | ⟨.clear,y,q,x⟩ => some (13,state .undo y (false::q) x)
  | ⟨.undo,false::y,q,x⟩ => some (14,state .undo y (true::q) x)
  | ⟨.undo,y,q,x⟩ => some (15,state .skip y q x)
  | ⟨.skip,y,q,false::x⟩ => some (20,state .sb (false::y) q x)
  | ⟨.skip,y,q,true::x⟩ => some (21,state .dec (true::y) q x)
  | ⟨.sb,y,q,false::x⟩ => some (28,state .skip (false::y) q x)
  | ⟨.sb,y,q,true::x⟩ => some (29,state .skip (true::y) q x)
  | ⟨.flush,false::y,q,x⟩ => some (17,state .flush y q x)
  | ⟨.flush,y,q,x⟩ => some (18,state .choose y q x)
  | _ => none

inductive Walk : State → State → Prop where
  | nil (s) : Walk s s
  | step {a b c} (i : Nat) : next a = some (i,b) → Walk b c → Walk a c

variable {a b c : State} {x y q : Bits}
theorem Walk.trans (p : Walk a b) (r : Walk b c) : Walk a c := by
  induction p with
  | nil => exact r
  | step i e _ ih => exact .step i e (ih r)
theorem once (i : Nat) (e : next a = some (i,b)) : Walk a b := .step i e (.nil _)

def val : Bits → Nat
  | [] => 0
  | false::q => 2 * val q
  | true::q => 2 * val q + 1

/-- Each return removes exactly the bit added at entry, whatever Y originally was.
    The boundary test is delayed until the caller has recovered all of Y. -/
theorem borrow (q y x : Bits) :
    (val q=0 ∧ Walk (state .dec y q x) (state .flush y [] x)) ∨
    ∃ r, val q=val r+1 ∧ Walk (state .dec y q x) (state .undo y r x) := by
  induction q generalizing y with
  | nil => exact .inl ⟨rfl,once 10 rfl⟩
  | cons b q ih =>
    cases b with
    | true =>
      exact .inr ⟨false::q,rfl,
        .step (b:=state .clear y q x) 12 rfl (once 13 rfl)⟩
    | false =>
      have e : Walk (state .dec y (false::q) x) (state .dec (false::y) q x) := once 11 rfl
      rcases ih (false::y) with ⟨h,g⟩ | ⟨r,h,g⟩
      · exact .inl ⟨by rw [val,h],(e.trans g).trans (once 17 rfl)⟩
      · refine .inr ⟨true::r,?_,(e.trans g).trans (once 14 rfl)⟩
        rw [val,val]; omega

theorem done (h : fence y) (x q : Bits) (v : val q = 0) :
    Walk (state .dec y q x) (state .choose y [] x) := by
  rcases borrow q y x with ⟨_,g⟩ | ⟨r,h',_⟩
  · apply g.trans
    cases y with
    | nil => exact once 18 rfl
    | cons b y => cases b with
      | false => exact (h rfl).elim
      | true => exact once 18 rfl
  · omega

def pack : Bits → Bits
  | [] => [true]
  | b::w => false :: b :: pack w
def file (rs : List Bits) := rs.flatMap pack

theorem transfer (w y q x : Bits) :
    Walk (state .skip y q (pack w ++ x)) (state .dec ((pack w).reverse ++ y) q x) := by
  induction w generalizing y with
  | nil => exact once 21 rfl
  | cons b w ih =>
    have e : Walk (state .skip y q (pack (b::w) ++ x))
        (state .sb (false::y) q (b::(pack w ++ x))) := once 20 rfl
    have d : Walk (state .sb (false::y) q (b::(pack w ++ x)))
        (state .skip (b::false::y) q (pack w ++ x)) := by
      cases b
      · exact once 28 rfl
      · exact once 29 rfl
    apply (e.trans d).trans
    simpa [pack,List.append_assoc] using ih (b::false::y)

theorem separator (w y : Bits) : fence ((pack w).reverse ++ y) := by
  induction w generalizing y with
  | nil => intro e; cases e
  | cons b w ih => simpa [pack,List.append_assoc] using ih (b::false::y)
theorem depart (h : fence y) (r x : Bits) :
    Walk (state .undo y r x) (state .skip y r x) := by
  cases y with
  | nil => exact once 15 rfl
  | cons b y => cases b with
    | false => exact (h rfl).elim
    | true => exact once 15 rfl

theorem seek (rs : List Bits) (y q x : Bits) (h : fence y) (v : val q=rs.length) :
    Walk (state .dec y q (file rs ++ x)) (state .choose ((file rs).reverse ++ y) [] x) := by
  induction rs generalizing q y with
  | nil => exact done h x q v
  | cons w rs ih =>
    rw [List.length_cons] at v
    rcases borrow q y (file (w::rs) ++ x) with ⟨e,_⟩ | ⟨r,e,g⟩
    · omega
    apply (g.trans (depart h _ _)).trans
    have j : file (w::rs) = pack w ++ file rs := List.flatMap_cons
    rw [j,List.append_assoc]
    apply (transfer w y r (file rs ++ x)).trans
    rw [List.reverse_append,List.append_assoc]
    exact ih _ _ (separator w y) (by omega)

theorem address (q : Bits) (b i : Bool) :
    val (i::b::q) = 4*val q + 2*b.toNat + i.toNat := by
  cases i <;> cases b <;> simp [val] <;> omega
theorem within {n q : Nat} (h : q<n) (b i : Bool) :
    4*q + 2*b.toNat + i.toNat < 4*n := by
  cases b <;> cases i <;> simp <;> omega

theorem select (rs : List Bits) (q : Bits) (b i : Bool) (x : Bits)
    (h : rs.length = 4*val q + 2*b.toNat + i.toNat) :
    Walk (state .dec [] (i::b::q) (file rs ++ x)) (state .choose (file rs).reverse [] x) := by
  simpa using seek rs [] (i::b::q) x (by intro e; cases e) ((address q b i).trans h.symm)

#print axioms Relay.Search.borrow
#print axioms Relay.Search.transfer
#print axioms Relay.Search.seek
#print axioms Relay.Search.within
#print axioms Relay.Search.select
end Relay.Search
