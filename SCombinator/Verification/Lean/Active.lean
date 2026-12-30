import PhaseTests
namespace Active
open Routes60 Phase
abbrev State := Nat × List Nat
variable {p i j m : Nat} {a : Nat → Bits} {w : Bits}
def keep (a : Nat → Bits) (i : Nat) (b : Bool) := b && !(a i).isEmpty
def labels (p : Nat) (a : Nat → Bits) : Nat → Bits → List Nat
 | _,[] => []
 | i,b::r => (if keep a i b then [i] else []) ++ labels p a ((i+1)%p) r
def encode (p : Nat) (a : Nat → Bits) (i : Nat) (w : Bits) : State :=
  (next p i w.length,labels p a i w)
def step (p : Nat) (a : Nat → Bits) : State → State
 | (j,[]) => (j,[])
 | (j,h::r) => (next p j (a h).length,r ++ labels p a j (a h))
def stops (p : Nat) (a : Nat → Bits) (s : State) :=
  ∃ n, (Cursor.run (step p a) n s).2 = []
theorem concat (hi : i<p) (a : Nat → Bits) (w v : Bits) :
    labels p a i (w++v) = labels p a i w ++ labels p a (next p i w.length) v := by
  induction w generalizing i with
  | nil => simp [labels,next,Nat.mod_eq_of_lt hi]
  | cons b w ih =>
    simp only [List.cons_append,labels,ih (Nat.mod_lt _ (by omega)),List.append_assoc,
      List.length_cons,next,Nat.mod_add_mod]
    rw [show i+1+w.length=i+(w.length+1) by omega]
theorem skip (a : Nat → Bits) (p i : Nat) (b : Bool) (w : Bits)
    (e : keep a i b = false) :
    encode p a i (b::w) = encode p a ((i+1)%p) w ∧
    Strict.source a p (i,b::w) = ((i+1)%p,w) := by
  constructor
  · simp [encode,labels,e,next,Nat.mod_add_mod,show i+1+w.length=i+(w.length+1) by omega]
  · cases b with
    | false => simp [Strict.source]
    | true =>
      simp [keep] at e
      simp [Strict.source,e]
theorem emit (hi : i<p) (a : Nat → Bits) (b : Bool) (w : Bits) (e : keep a i b = true) :
    step p a (encode p a i (b::w)) =
    encode p a ((i+1)%p) (w ++ if b then a i else []) := by
  have t : b=true := (Bool.and_eq_true _ _ |>.mp e).1
  subst b
  simp only [encode,labels,e,↓reduceIte,List.singleton_append,step,List.length_append,
    List.length_cons,concat (Nat.mod_lt (i+1) (show 0<p by omega)),next,Nat.mod_add_mod]
  rw [show i+1+w.length=i+(w.length+1) by omega]
  congr 2 <;> omega
theorem actual (hi : i<p) (a : Nat → Bits) (w : Bits) :
    (labels p a i w = [] → Strict.stops (Strict.source a p) (i,w)) ∧
    (labels p a i w ≠ [] → ∃ j v, j<p ∧
      step p a (encode p a i w) = encode p a j v ∧
      (Strict.stops (Strict.source a p) (i,w) ↔ Strict.stops (Strict.source a p) (j,v))) := by
  induction w generalizing i with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun h => False.elim (h rfl)⟩
  | cons b w ih =>
    have h := stepStop a p (i,b::w)
    cases e : keep a i b with
    | true =>
      refine ⟨by simp [labels,e],fun _ => ⟨_,_,Nat.mod_lt _ (by omega),emit hi a b w e,h⟩⟩
    | false =>
      obtain ⟨g,f⟩ := skip a p i b w e
      rw [f] at h
      rw [g,labels,e]
      simp only [Bool.false_eq_true,↓reduceIte,List.nil_append]
      obtain ⟨u,v⟩ := ih (Nat.mod_lt _ (by omega))
      refine ⟨fun k => h.mpr (u k),?_⟩
      intro k
      obtain ⟨j,r,hj,y,z⟩ := v k
      exact ⟨j,r,hj,y,h.trans z⟩
theorem tail (g : State → State) (n : Nat) (x : State) :
    Cursor.run g (n+1) x = Cursor.run g n (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih
theorem exactStop (hi : i<p) (a : Nat → Bits) (w : Bits) :
    stops p a (encode p a i w) ↔ Strict.stops (Strict.source a p) (i,w) := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing i w with
    | zero => exact (actual hi a w).1 h
    | succ n ih =>
      by_cases k : labels p a i w = []
      · exact (actual hi a w).1 k
      obtain ⟨j,r,hj,e,v⟩ := (actual hi a w).2 k
      rw [tail,e] at h
      exact v.mpr (ih hj r h)
  · rintro ⟨n,h⟩
    induction n generalizing i w with
    | zero =>
      change w = [] at h
      subst w
      exact ⟨0,rfl⟩
    | succ n ih =>
      cases w with
      | nil => exact ⟨0,rfl⟩
      | cons b w =>
        rw [Strict.tailRun] at h
        cases e : keep a i b with
        | false =>
          obtain ⟨g,f⟩ := skip a p i b w e
          rw [f] at h
          rw [g]
          exact ih (Nat.mod_lt _ (by omega)) w h
        | true =>
          rw [Strict.source] at h
          obtain ⟨k,t⟩ := ih (Nat.mod_lt _ (by omega)) _ h
          exact ⟨k+1,by rw [tail,emit hi a b w e]; exact t⟩
def mass (f : Nat → Nat) (xs : List Nat) := (xs.map f).sum
structure Budget (p : Nat) (a : Nat → Bits) (f : Nat → Nat) : Prop where
  pos : ∀ i, i<p → 0<f i
  bound : ∀ h j, h<p → j<p → mass f (labels p a j (a h)) ≤ f h
variable {f : Nat → Nat} {s : State}
def Good (p : Nat) (f : Nat → Nat) (m : Nat) (s : State) :=
  s.1<p ∧ (∀ h ∈ s.2, h<p) ∧ mass f s.2 ≤ m
theorem legal (hi : i<p) (a : Nat → Bits) (w : Bits) : ∀ h ∈ labels p a i w, h<p := by
  induction w generalizing i with
  | nil => simp [labels]
  | cons b w ih =>
    have t := ih (Nat.mod_lt (i+1) (show 0<p by omega))
    rw [labels]
    split <;> simp [hi] <;> exact t
theorem invariant (b : Budget p a f) (g : Good p f m s) : Good p f m (step p a s) := by
  obtain ⟨j,_|⟨h,r⟩⟩ := s
  · exact g
  obtain ⟨hj,hr,e⟩ := g
  change j<p at hj
  change ∀ x ∈ h::r, x<p at hr
  have t := b.bound h j (hr h (by simp)) hj
  refine ⟨Nat.mod_lt _ (by omega),?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with l|l
    · exact hr x (by simp [l])
    · exact legal hj _ _ _ l
  · simp only [step,mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at e t ⊢
    omega
def words (p : Nat) : Nat → List (List Nat)
 | 0 => [[]]
 | k+1 => [] :: (List.range p).flatMap (fun x => (words p k).map (x::·))
def states (p m : Nat) := (List.range p).flatMap (fun x => (words p m).map (x,·))
theorem cardWords (p n : Nat) : (words p n).length < (p+1)^(n+1) + 1 := by
  have helper (l : List Nat) (w : List (List Nat)) :
      (l.flatMap (fun x => w.map (x::·))).length = l.length*w.length := by
    induction l with
    | nil => simp
    | cons h t ih => simp [ih,Nat.add_mul,Nat.add_comm]
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.length_cons,helper,List.length_range,Nat.pow_succ _ (n+1),Nat.mul_add,Nat.mul_one]
    have v := Nat.mul_le_mul_left p (show (words p n).length ≤ (p+1)^(n+1) by omega)
    rw [Nat.mul_comm p ((p+1)^(n+1))] at v
    have e : 0 < (p+1)^(n+1) := Nat.pow_pos (by omega)
    omega
theorem coverage (b : Budget p a f) (g : Good p f m s) : s ∈ states p m := by
  obtain ⟨j,r⟩ := s
  obtain ⟨hj,hr,e⟩ := g
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨r,?_,rfl⟩⟩
  change ∀ x ∈ r,x<p at hr
  change mass f r ≤ m at e
  clear hj
  induction m generalizing r with
  | zero =>
    cases r with
    | nil => simp [words]
    | cons x r =>
      have t := b.pos x (hr x (by simp))
      simp [mass] at e
      omega
  | succ k ih =>
    cases r with
    | nil => simp [words]
    | cons x r =>
      have t := b.pos x (hr x (by simp))
      rw [words]
      refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (hr x (by simp)),
        List.mem_map.mpr ⟨r,ih _ (fun i h => hr i (by simp [h])) ?_,rfl⟩⟩))
      simp only [mass,List.map_cons,List.sum_cons] at e ⊢
      omega
def check (p : Nat) (a : Nat → Bits) : Nat → List State → State → Bool
 | 0,_,s => s.2.isEmpty
 | n+1,seen,s => if s.2.isEmpty then true else if s ∈ seen then false
    else check p a n (s::seen) (step p a s)
def First (p : Nat) (a : Nat → Bits) (s : State) (n : Nat) :=
  (Cursor.run (step p a) n s).2=[] ∧ ∀ k, k<n → (Cursor.run (step p a) k s).2 ≠ []
theorem first (h : stops p a s) : ∃ n, First p a s n := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : ∃ k, k<n ∧ (Cursor.run (step p a) k s).2=[]
    · obtain ⟨k,l,m⟩ := g
      exact ih k l m
    · exact ⟨n,h,fun k l m => g ⟨k,l,m⟩⟩
theorem capacity (p m : Nat) : (states p m).length ≤ p * (p+1)^(m+1) := by
  have helper (l : List Nat) : (l.flatMap (fun x => (words p m).map (x,·))).length =
      l.length*(words p m).length := by
    induction l with
    | nil => simp
    | cons h t ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [states,helper,List.length_range]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (cardWords p m))
theorem safe (fuel : Nat) (seen : List State) (h : check p a fuel seen s = true) : stops p a s := by
  induction fuel generalizing seen s with
  | zero => exact ⟨0,List.isEmpty_iff.mp h⟩
  | succ k ih =>
    rw [check] at h
    split at h
    · exact ⟨0,List.isEmpty_iff.mp (by assumption)⟩
    split at h
    · contradiction
    obtain ⟨j,t⟩ := ih _ h
    exact ⟨j+1,by rw [tail]; exact t⟩
theorem enough (b : Budget p a f) (g : Good p f m s) (h : First p a s n)
    (fuel : Nat) (seen : List State) (hs : seen.Nodup) (inSet : seen ⊆ states p m)
    (large : (states p m).length ≤ seen.length + fuel)
    (fresh : ∀ t ∈ seen, ∀ k, k ≤ n → (Cursor.run (step p a) k t).2 ≠ []) :
    check p a fuel seen s = true := by
  induction fuel generalizing s n seen with
  | zero =>
    have diff : s ∉ seen := fun u => fresh s u n (by omega) h.1
    have nd := List.nodup_cons.mpr (And.intro diff hs)
    have l := nd.length_le_of_subset (show s::seen ⊆ states p m by
      intro x hx
      rcases List.mem_cons.mp hx with e|e
      · exact e.symm ▸ coverage b g
      · exact inSet e)
    simp only [List.length_cons] at l
    omega
  | succ k ih =>
    rw [check]
    split
    · rfl
    have diff : s ∉ seen := fun u => fresh s u n (by omega) h.1
    rw [ite_eq_right_iff.mpr (fun z => False.elim (diff z))]
    cases n with
    | zero =>
      have t : s.2 = [] := h.1
      simp_all
    | succ n =>
      apply ih (invariant b g) (n:=n)
      · exact ⟨by rw [← tail]; exact h.1,fun j l => by rw [← tail]; exact h.2 _ (by omega)⟩
      · exact List.nodup_cons.mpr ⟨diff,hs⟩
      · intro x hx
        rcases List.mem_cons.mp hx with e|e
        · exact e.symm ▸ coverage b g
        · exact inSet e
      · simp only [List.length_cons]; omega
      · intro t ht j e
        rcases List.mem_cons.mp ht with eq|u
        · subst t; exact h.2 _ (by omega)
        · exact fresh t u j (by omega)
def decideQueue (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (s : State) :=
  check p a (p*(p+1)^(mass f s.2 + 1)) [] s
theorem correct (b : Budget p a f) (hi : i<p) (w : Bits) :
    decideQueue p a f (encode p a i w) = true ↔ Strict.stops (Strict.source a p) (i,w) := by
  rw [← exactStop hi]
  constructor
  · exact safe _ _
  · intro t
    obtain ⟨n,h⟩ := first t
    have g : Good p f (mass f (encode p a i w).2) (encode p a i w) :=
      ⟨Nat.mod_lt _ (by omega),legal hi a w,Nat.le_refl _⟩
    exact enough b g h _ [] (by simp) (by simp) (by simp only [List.length_nil,Nat.zero_add]; exact capacity _ _) (by simp)
#print axioms exactStop
#print axioms correct
end Active
