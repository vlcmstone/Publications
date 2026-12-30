import OrderCheck
namespace Phase
open Routes60
variable {p i j n : Nat} {a : Nat → Bits} {w : Bits}
def next (p i n : Nat) := (i+n)%p
def out (p : Nat) (a : Nat → Bits) : Nat → Bits → Bits
 | _,[] => []
 | i,b::w => (if b then a i else []) ++ out p a ((i+1)%p) w
theorem turn (p : Nat) (a : Nat → Bits) (i : Nat) (hi : i<p) (w r : Bits) :
    Cursor.run (Strict.source a p) w.length (i,w++r) =
    (next p i w.length,r ++ out p a i w) := by
  induction w generalizing i r with
  | nil => simp [next,Cursor.run,out,Nat.mod_eq_of_lt hi]
  | cons b w ih =>
    rw [List.length_cons,Strict.tailRun,List.cons_append,Strict.source,List.append_assoc,
        ih _ (Nat.mod_lt _ (by omega))]
    simp only [out,List.append_assoc,next,Nat.mod_add_mod]
    rw [show i+1+w.length=i+(w.length+1) by omega]
theorem stepStop (a : Nat → Bits) (p : Nat) (s : Strict.State) :
    Strict.stops (Strict.source a p) s ↔ Strict.stops (Strict.source a p) (Strict.source a p s) := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero =>
      obtain ⟨i,w⟩ := s
      change w = [] at h
      subst w
      exact ⟨0,rfl⟩
    | succ k => exact ⟨k,by rw [Strict.tailRun] at h; exact h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,by rw [Strict.tailRun]; exact h⟩
theorem passStop (hi : i<p) (a : Nat → Bits) (w : Bits) :
    Strict.stops (Strict.source a p) (i,w) ↔
    Strict.stops (Strict.source a p) (next p i w.length,out p a i w) := by
  have g (k : Nat) (s : Strict.State) :
      Strict.stops (Strict.source a p) s ↔ Strict.stops (Strict.source a p) (Cursor.run (Strict.source a p) k s) := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (stepStop _ _ _)
  have t := turn p a i hi w []
  rw [List.append_nil,List.nil_append] at t
  exact (g w.length _).trans (by rw [t])
def scan (p : Nat) (f : Nat → Bool) : Nat → Bits → Bool
 | _,[] => true
 | i,b::w => ((!b) || f i) && scan p f ((i+1)%p) w
def dead (p : Nat) (a : Nat → Bits) (j : Nat) : Nat → Nat → Bool
 | 0,_ => false
 | k+1,i => scan p (dead p a j k) j (a i)
def Aligned (p : Nat) (a : Nat → Bits) := ∀ i, i<p → (a i).length%p = 0
theorem append (p : Nat) (f : Nat → Bool) (i : Nat) (hi : i<p) (w v : Bits) :
    scan p f i (w++v) = (scan p f i w && scan p f (next p i w.length) v) := by
  induction w generalizing i with
  | nil => simp [next,scan,Nat.mod_eq_of_lt hi]
  | cons b w ih =>
    simp only [List.cons_append,scan,List.length_cons,ih _ (Nat.mod_lt _ (by omega)),next,
      Nat.mod_add_mod,Bool.and_assoc]
    rw [show i+1+w.length=i+(w.length+1) by omega]
theorem reset (hi : i<p) (h : n%p=0) : next p i n = i := by
  simp [next,Nat.add_mod i n p,h,Nat.mod_eq_of_lt hi]
theorem lengthOut (h : Aligned p a) (hi : i<p) (w : Bits) :
    (out p a i w).length%p=0 := by
  induction w generalizing i with
  | nil => simp [out]
  | cons b w ih =>
    cases b
    · exact ih (Nat.mod_lt _ (by omega))
    · rw [out,ite_eq_left_iff.mpr (by simp),List.length_append,Nat.add_mod,h i hi,ih (Nat.mod_lt _ (by omega))]
      simp
theorem transfer (h : Aligned p a) (hi : i<p) (hj : j<p) (n : Nat) (w : Bits) :
    scan p (dead p a j (n+1)) i w = scan p (dead p a j n) j (out p a i w) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih (Nat.mod_lt _ (by omega))
    · simp only [scan,out,↓reduceIte,Bool.not_true,Bool.false_or,append p _ j hj,reset hj (h i hi),
        ih (Nat.mod_lt _ (by omega))]
      rfl
theorem mono {f g : Nat → Bool} (le : ∀ i, i<p → f i = true → g i = true)
    (hi : i<p) (w : Bits) (h : scan p f i w = true) : scan p g i w = true := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [scan,Bool.and_eq_true] at h ⊢
    exact ⟨by cases b; exact rfl; exact le i hi h.1, ih (Nat.mod_lt _ (by omega)) h.2⟩
theorem grows (hj : j<p) (a : Nat → Bits) (n i : Nat) (hi : i<p)
    (h : dead p a j n i = true) : dead p a j (n+1) i = true := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih => exact mono ih hj (a i) h
def live (p : Nat) (a : Nat → Bits) (j n : Nat) :=
  (List.range p).filter fun i => !(dead p a j n i)
theorem stable (hj : j<p) (a : Nat → Bits) :
    ∀ i, i<p → dead p a j p i = dead p a j (p+1) i := by
  let D := dead p a j
  let V := live p a j
  have decrease (n : Nat) : (V (n+1)).Sublist (V n) := by
    suffices V (n+1) = (V n).filter (fun i => !(D (n+1) i)) by
      rw [this]; exact List.filter_sublist
    unfold V live
    rw [List.filter_filter]
    apply List.filter_congr
    intro i hi
    have t := grows hj a n i (List.mem_range.mp hi)
    unfold D
    cases e : dead p a j n i with
    | false => simp
    | true => simp [t e]
  have claim (n : Nat) : (∀ i, i<p → D n i = D (n+1) i) ∨ (V (n+1)).length + n < p := by
    induction n with
    | zero =>
      by_cases h : (V 1).length = (V 0).length
      · left
        intro i hi
        have m : i ∈ V 1 := by rw [(decrease 0).eq_of_length h]; simp [V,live,dead,hi]
        simp only [V,live,List.mem_filter,Bool.not_eq_true'] at m
        exact m.2.symm
      · right
        have l : (V 1).length ≤ (V 0).length := (decrease 0).length_le
        have e : (V 0).length ≤ p := by unfold V live; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
        change (V 1).length + 0 < p; omega
    | succ n ih =>
      rcases ih with g|g
      · left
        intro i _
        apply Bool.eq_iff_iff.mpr
        exact ⟨mono (fun i h t => (g i h).symm.trans t) hj (a i),
          mono (fun i h t => (g i h).trans t) hj (a i)⟩
      · have l : (V (n+2)).length ≤ (V (n+1)).length := (decrease (n+1)).length_le
        by_cases e : (V (n+2)).length = (V (n+1)).length
        · left
          intro i hi
          have u : i ∈ V (n+2) ↔ i ∈ V (n+1) := by rw [(decrease (n+1)).eq_of_length e]
          simp [V,live,hi] at u
          unfold D
          exact Bool.eq_iff_iff.mpr (by simp_all)
        · right; change (V (n+2)).length + (n+1) < p; omega
  exact (claim p).resolve_right (by omega)
theorem scanSound (h : Aligned p a) (hi : i<p) (n : Nat) (w : Bits)
    (test : scan p (dead p a (next p i w.length) n) i w = true) :
    Strict.stops (Strict.source a p) (i,w) := by
  apply (passStop hi a w).mpr
  have hj : next p i w.length < p := Nat.mod_lt _ (by omega)
  induction n generalizing i w with
  | zero =>
    suffices out p a i w = [] from ⟨0,this⟩
    clear hj
    induction w generalizing i with
    | nil => rfl
    | cons b w ih =>
      cases b
      · exact ih (Nat.mod_lt _ (by omega)) test
      · simp [scan,dead] at test
  | succ n ih =>
    rw [transfer h hi hj] at test
    apply (passStop hj a _).mpr
    apply ih hj
    · rw [reset hj (lengthOut h hi w)]; exact test
    · exact Nat.mod_lt _ (by omega)
theorem later (a : Nat → Bits) (p : Nat) (s : Strict.State) (n k : Nat)
    (e : (Cursor.run (Strict.source a p) n s).2 = []) :
    (Cursor.run (Strict.source a p) n (Cursor.run (Strict.source a p) k s)).2 = [] := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [Cursor.run,← Strict.tailRun,Cursor.run]
    generalize Cursor.run (Strict.source a p) n (Cursor.run (Strict.source a p) k s) = t at *
    obtain ⟨j,v⟩ := t
    change v = [] at ih
    subst v
    rfl
theorem complete (h : Aligned p a) (hi : i<p) (w : Bits) (n : Nat)
    (hit : (Cursor.run (Strict.source a p) n (i,w)).2 = []) :
    scan p (dead p a (next p i w.length) p) i w = true := by
  induction n generalizing i w with
  | zero =>
    change w = [] at hit
    subst w
    rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      let v := b::w
      let j := next p i v.length
      have hj : j<p := Nat.mod_lt _ (by omega)
      have t := turn p a i hi v []
      rw [List.append_nil,List.nil_append] at t
      rw [Strict.tailRun] at hit
      have f := later a p _ n w.length hit
      rw [← Strict.tailRun] at f
      change (Cursor.run (Strict.source a p) n (Cursor.run (Strict.source a p) v.length (i,v))).2 = [] at f
      rw [t] at f
      have g := ih hj _ f
      rw [reset hj (lengthOut h hi v)] at g
      apply mono (f:=dead p a j (p+1)) (fun k hk e => (stable hj a k hk).trans e) hi
      rw [transfer h hi hj]
      exact g
theorem criterion (h : Aligned p a) (hi : i<p) (w : Bits) :
    scan p (dead p a (next p i w.length) p) i w = true ↔ Strict.stops (Strict.source a p) (i,w) :=
  ⟨scanSound h hi _ w,fun ⟨n,f⟩ => complete h hi w n f⟩
open Head45 Head45.Term Return47 Dir Indexed Reflection Multi Branch
def mask (p : Nat) (f : Nat → Bool) (i : Nat) : Nat → Bits
 | 0 => []
 | n+1 => f i :: mask p f ((i+1)%p) n
theorem width (p : Nat) (f : Nat → Bool) (i n : Nat) : (mask p f i n).length = n := by
  induction n generalizing i <;> simp [mask, *]

variable {u : Term}
variable {yes no : Nat}
theorem overflow (w z : Bits) (h : z.length < w.length)
    (a : At u (flag yes) (flag no) A (L w) (Branch.R 0 z)) : ∃ x, Go u (flag no) x := by
  induction z generalizing w with
  | nil =>
    cases w with
    | nil => simp at h
    | cons b w =>
      cases b
      · obtain ⟨x,g,_,v⟩ := lb a
        exact ⟨_,g.thenGo ((show Via x (flag no) from v).rd x)⟩
      · obtain ⟨x,g,_,v⟩ := lg a
        exact ⟨_,g.thenGo ((show Via x (flag no) from v).re x)⟩
  | cons c z ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      simp only [List.length_cons] at h
      cases b
      · exact ih w (by omega) (Branch.take (k:=0) c a)
      · cases c
        · exact ih (false::w) (by simp; omega) (Branch.double (k:=0) (l:=b0::L w) (r:=Branch.R 0 z) a)
        · exact ih w (by omega) (Branch.same (k:=0) true a)
theorem read (p : Nat) (f : Nat → Bool) (i : Nat) (w : Bits)
    (a : At u (flag yes) (flag no) A (L w) (Branch.R 0 (mask p f i w.length))) :
    ∃ x, Go u (flag (if scan p f i w then yes else no)) x := by
  induction w generalizing i with
  | nil =>
    obtain ⟨x,g,b,_⟩ := a
    exact ⟨_,g.thenGo ((show Next x (flag yes) from b) x)⟩
  | cons b w ih =>
    rw [List.length_cons,mask] at a
    cases b
    · exact ih _ (Branch.take (k:=0) (f i) a)
    · cases e : f i with
      | true =>
        rw [e] at a
        simp only [scan,e, Bool.not_true,Bool.false_or,Bool.true_and]
        exact ih _ (Branch.same (k:=0) true a)
      | false =>
        rw [e] at a
        have v := Branch.double (k:=0) (l:=b0::L w) (r:=Branch.R 0 (mask p f ((i+1)%p) w.length)) a
        obtain ⟨x,g⟩ := overflow (false::w) (mask p f ((i+1)%p) w.length) (by rw [width]; simp) v
        simp [scan,e]
        exact ⟨_,g⟩
def key (p : Nat) (a : Nat → Bits) (i n : Nat) := mask p (dead p a (next p i n) p) i n
def seedP (p : Nat) (a : Nat → Bits) (i : Nat) (w : Bits) :=
  Routes60.seed (flag 1) (flag 0) (L w) (Branch.R 0 (key p a i w.length))
theorem output (h : Aligned p a) (hi : i<p) (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (seedP p a i w) r) ↔ Strict.stops (Strict.source a p) (i,w) := by
  let f := dead p a (next p i w.length) p
  obtain ⟨x,_,g⟩ := read (yes:=1) (no:=0) (u:=seedP p a i w) p f i w (start _ _ _ _)
  obtain ⟨l,path⟩ := g r
  have v := sound path
  rw [treeSp,treeSp] at v
  have t : Hit Steps (target (if scan p f i w then 1 else 0)) (plug (seedP p a i w) r) := ⟨x::l,v⟩
  rw [serialHit (rigid 1),← criterion h hi w]
  change _ ↔ scan p f i w = true
  constructor
  · intro j
    have e := unique ((reflectHit (rigid _)).mpr j) ((reflectHit (rigid _)).mpr t)
    split at e
    · assumption
    · contradiction
  · intro j
    simp only [j,↓reduceIte] at t
    exact t
open Rank in
theorem closed (p : Nat) (a : Nat → Bits) (i : Nat) (w : Bits) : Closed (seedP p a i w) := by
  have ll (v : Bits) : Clean (L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (ask b ++ L v)
      cases b <;> simp [ask,ih]
  have rr (k : Nat) (v : Bits) : Clean (Branch.R k v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      have t : Closed (loan k) := cleanOp B (clLs _)
      change Clean (slot k b ++ Branch.R k v)
      cases b <;> simp [slot,t,ih]
  have m (v : Wd) (x : Term) (hx : Closed x) (h : Clean v) : Closed (cells v x) := by
    induction v with
    | nil => exact hx
    | cons b v ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have leftOk := m _ (flag 1) (by trivial) (ll w)
  have rightOk := m _ (flag 0) (by trivial) (rr 0 (key p a i w.length))
  simp [seedP,Routes60.seed,plain,t,o,f0,Closed,leftOk,rightOk]
def tableB (i : Nat) : Bits := if i=0 then [] else [false,true]
theorem alignedB : Aligned 2 tableB := by
  intro i _
  unfold tableB
  split <;> decide
theorem testB (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (seedP 2 tableB 0 w) r) ↔ Strict.stops Strict.B (0,w) :=
  output alignedB (by decide) w r
theorem separate (r : W) :
    Hit Serial (target 1) (plug (seedP 2 tableB 0 Strict.c) r) ∧
    ¬ Hit Serial (target 1) (plug (seedP 2 tableB 0 Strict.d) r) :=
  ⟨(testB _ _).mpr Strict.stopB,fun h => Strict.liveB ((testB _ _).mp h)⟩
#print axioms criterion
#print axioms closed
#print axioms output
#print axioms separate
end Phase
