import F50PriceBound

/- The six sizes are evaluated from the actual physical writers.
   Only successful questions plus 26 fixed steps per winner are billed. -/
namespace Fixed50.Price
open Bare Relay Physical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def gain (l : List Nat) := (l.map added).sum
def bodyTags (p : Word) := p.map takeId ++ [64] ++ p.reverse.map giveId
theorem wrap (p : Word) : preamble p = bodyTags p ++ [50] := by
  simp only [preamble,bodyTags,List.append_assoc]

theorem sizes :
    added 64 = 193 ∧ added 50 = 103 ∧
    (∀ b, added (takeId b)=155) ∧ (∀ b, added (giveId b)=193) := by
  refine ⟨?_,?_,?_,?_⟩
  · rfl'
  · rfl'
  · intro b; cases b <;> rfl'
  · intro b; cases b <;> rfl'

theorem tags (b : Bool) (p : Word) :
    bodyTags (b::p) = takeId b :: (bodyTags p ++ [giveId b]) := by
  simp [bodyTags,List.reverse_cons,List.append_assoc]

theorem total (p : Word) : gain (bodyTags p) = 348*p.length+193 := by
  induction p with
  | nil => exact sizes.1
  | cons b p ih =>
    rw [tags]
    unfold gain at ih ⊢
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,ih,sizes.2.2.1 b]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sizes.2.2.2 b,List.length_cons]
    omega

theorem extension (r : List Nat) (i j : Nat) :
    residence (r++[i,j]) = residence (r++[j]) + gain r + added i := by
  induction r with
  | nil => simp [gain,residence]
  | cons a r ih =>
    have h : gain (a::r) = added a + gain r := by rw [gain,List.map_cons,List.sum_cons]; rfl
    rw [List.cons_append,List.cons_append,residence.eq_2 a (r++[i,j]),residence.eq_2 a (r++[j]),ih,h]
    have d : (r++[i,j]).length=(r++[j]).length+1 := by simp
    rw [d,Nat.add_mul _ 1,Nat.one_mul]
    omega

theorem growth (p : Word) : gain (preamble p) = 348*p.length+296 := by
  have t := total p
  rw [wrap]
  unfold gain at t ⊢
  rw [List.map_append,List.sum_append,t]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,sizes.2.1]
  omega

theorem aggregate (p : Word) : residence (preamble p) = (p.length+1)*(329*p.length+193) := by
  induction p with
  | nil =>
    change residence [64,50] = 193
    change 1*added 64+(0*added 50+0)=193
    rw [sizes.1,Nat.zero_mul]
  | cons b p ih =>
    rw [wrap]
    rw [tags,List.cons_append,List.append_assoc]
    change residence (takeId b :: (bodyTags p ++ [giveId b,50])) = _
    rw [residence,extension,total,sizes.2.2.1 b,sizes.2.2.2 b]
    rw [wrap] at ih
    rw [ih]
    have count : (bodyTags p).length=2*p.length+1 := by
      simp only [bodyTags,List.length_append,List.length_map,List.length_reverse,List.length_cons,List.length_nil]
      omega
    have d : (bodyTags p ++ [giveId b,50]).length = 2*p.length+3 := by
      rw [List.length_append,count]
      rfl
    rw [d,List.length_cons]
    have alg (m : Nat) : (m+1+1)*(329*(m+1)+193) =
        (m+1)*(329*m+193)+658*m+851 := by
      rw [Nat.add_mul (m+1) 1,Nat.one_mul]
      rw [show 329*(m+1)+193 = 329*m+193+329 by omega]
      rw [Nat.mul_add (m+1) (329*m+193) 329]
      omega
    rw [alg]
    omega

theorem formula (p z : Word) :
    amount (depth (channel p z)) (preamble p) =
      (p.length+1)*(27016+10332*p.length+560*z.length) := by
  have c : (preamble p).length = (p.length+1)*2 := by
    have := (Fixed50.loading p z).2.1
    omega
  rw [amount,c,aggregate,depth,lengthChannel,Nat.mul_left_comm 26,
      Nat.mul_assoc (p.length+1) 2,← Nat.mul_add (p.length+1),Nat.mul_left_comm 28,
      ← Nat.mul_add (p.length+1)]
  apply congrArg (fun k => (p.length+1)*k)
  omega

theorem lowerSignal {p z : Word} {i : Nat} {x : Tree}
    (e : orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x)
    (h : Beacon.On x) :
    13+(p.length+1)*(27016+10332*p.length+560*z.length) ≤ i := by
  rw [← formula]
  exact earliest (quiet (Fixed50.loading p z).1) e h

#print axioms Fixed50.Price.wrap
#print axioms Fixed50.Price.sizes
#print axioms Fixed50.Price.tags
#print axioms Fixed50.Price.total
#print axioms Fixed50.Price.extension
#print axioms Fixed50.Price.growth
#print axioms Fixed50.Price.aggregate
#print axioms Fixed50.Price.formula
#print axioms Fixed50.Price.lowerSignal
end Fixed50.Price
