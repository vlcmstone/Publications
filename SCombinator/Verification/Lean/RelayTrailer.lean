import RelayBlocks

/- The physical header depends on the state count, not the table.
   The two actions for a given input symbol need not agree. -/
namespace Relay.Trailer
open Search (Bits pack file val)
open ROM (little record table entry)
set_option maxHeartbeats 1500000
variable {n : Nat}

def width (n : Nat) := max 1 (little (n-1)).length
def Allowed (n k : Nat) :=
  4*n + width n ≤ k ∧ k ≤ 4*n*(5+2*width n)+width n ∧ (k-4*n-width n)%2 = 0

theorem mono (y : Nat) : ∀ x ≤ y, (little x).length ≤ (little y).length := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro x h
    by_cases u : x = 0
    · subst x
      rw [little]
      simp
    have v : y ≠ 0 := by omega
    have k := ih (y/2) (by omega) (x/2) (by omega)
    have step (a : Nat) (ne : a ≠ 0) : (little a).length=(little (a/2)).length+1 := by
      rw [little,ite_eq_right ne,List.length_cons]
    rw [step x u,step y v]
    omega

theorem fits (p : Fin n) : (little p.val).length ≤ width n := by
  have g := mono (n-1) p.val (by omega)
  exact Nat.le_trans g (Nat.le_max_right _ _)
theorem length (p : Fin n) : (Blocks.trailer p).length = width n := by
  change (List.replicate (width n - (little p.val).length) false ++
    (little p.val).reverse).length = _
  rw [List.length_append,List.length_replicate,List.length_reverse]
  exact Nat.sub_add_cancel (fits p)

theorem padded (x : Bits) (k : Nat) : val (x ++ List.replicate k false) = val x := by
  induction x with
  | nil =>
    rw [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => change 2 * val (List.replicate k false) = 0; rw [ih]; rfl
  | cons b x ih => cases b <;> simp only [List.cons_append,val,ih]
def state (n : Nat) (r : Bits) := val (r.drop (r.length-width n)).reverse

theorem read (p : Fin n) (M : ROM.Machine n) :
    state n (Cycle.image p M (Blocks.trailer p)) = p.val := by
  rw [state,Cycle.image,List.length_append,length,Nat.add_sub_cancel,List.drop_left]
  simp only [Blocks.trailer,List.reverse_append,List.reverse_reverse,List.reverse_replicate,
    padded,ROM.value]

theorem packSize (w : Bits) : (pack w).length = 1+2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [pack,List.length_cons,List.length_cons,ih,List.length_cons]
    omega
theorem small (p : Fin n) (a : Option (Fin n × Bool × Bool)) :
    (record p a).length ≤ 2+width n := by
  rcases a with _|⟨s,w,d⟩
  · simp [record]
  · have g := fits (ROM.rename p s)
    rw [record,List.length_cons,List.length_cons,List.length_reverse]
    omega
theorem boundFile (xs : List Bits) (h : ∀ t ∈ xs, t.length ≤ 2+width n) :
    ∃ k, (file xs).length = xs.length + 2*k ∧
      (file xs).length ≤ xs.length * (5+2*width n) := by
  induction xs with
  | nil => exact ⟨0,rfl,by simp [file]⟩
  | cons a xs ih =>
    obtain ⟨k,e,b⟩ := ih (fun t m => h t (List.mem_cons_of_mem _ m))
    have u := h a (by simp)
    have f : file (a::xs) = pack a ++ file xs := List.flatMap_cons
    refine ⟨k+a.length,?_⟩
    rw [f,List.length_append,packSize,List.length_cons,Nat.add_mul xs.length 1 (5+2*width n),Nat.one_mul]
    omega
theorem bounds (p : Fin n) (M : ROM.Machine n) :
    Allowed n (Cycle.image p M (Blocks.trailer p)).length := by
  have good : ∀ t ∈ table p M, t.length ≤ 2+width n := by
    intro t h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact small p _
  obtain ⟨k,e,b⟩ := boundFile _ good
  have d : (table p M).length=4*n := List.length_ofFn
  rw [d] at e b
  rw [Allowed,Cycle.image,List.length_append,length]
  omega

#print axioms Relay.Trailer.mono
#print axioms Relay.Trailer.fits
#print axioms Relay.Trailer.length
#print axioms Relay.Trailer.read
#print axioms Relay.Trailer.packSize
#print axioms Relay.Trailer.boundFile
#print axioms Relay.Trailer.bounds
end Relay.Trailer
