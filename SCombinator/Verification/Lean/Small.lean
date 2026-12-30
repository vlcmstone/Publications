import Pack
namespace Pack
open Stride Stride.RM SizeH Head45
set_option maxHeartbeats 4000000
variable {d m n k : Nat}
def short (r : Table d) := ∀ a ∈ r, a.2.length ≤ 2
theorem control (s : Table m) (g : short s) :
 wt (ctrl s) ≤ 4 + s.length * rowBound m := by
 induction s with
 | nil => simp [ctrl,wt]
 | cons x s ih =>
   obtain ⟨i,w⟩ := x
   have b := boundLine i w (ctrl s) (g (i,w) (by simp))
   have h := ih (fun a e => g _ (by simp [e]))
   simp only [ctrl,List.length_cons,Nat.succ_mul]
   omega

theorem shrink (p : Fin m → Fin d) (r : Table d) (g : short r) : short (packRows p r) := by
 suffices ∀ l, short (listRows p r l) from this _
 induction r with
 | nil => simp [short,listRows]
 | cons x r ih =>
   intro l
   cases l with
   | nil => simp [short,listRows]
   | cons i l =>
     intro a h
     rcases List.mem_cons.mp h with e|e
     · subst a
       have u := g x (by simp)
       simp only [fuse]
       split
       · split <;> simp_all
       · simpa
     exact ih (fun z k => g z (by simp [k])) l a e

theorem rowShort (P : Program n k) : short (program P) := by
 intro a h
 obtain ⟨j,_,e⟩ := List.mem_flatMap.mp h
 unfold RM.row at e
 cases h1 : P j <;> simp [h1] at e <;> grind
theorem distBound (c : Store m) (h : ∀ i, c i ≤ 1) : distance c ≤ 3*m := by
 have b (l : List (Fin m)) :
    (l.map fun i => diff (initial m i) (c i)).foldr max 0 ≤ 3*m := by
   induction l with
   | nil => simp
   | cons i l ih =>
     rw [List.map_cons,List.foldr_cons]
     apply Nat.max_le.mpr
     have := h i
     refine ⟨?_,ih⟩
     unfold diff initial M; omega
 exact b _
theorem directLength (c : Store m) (t : Nat) : (direct c t).length = t := by
 induction t <;> simp [direct, *]
theorem bound (r : Table m) (g : short r) (len : r.length ≤ m)
 (c : Store m) (h : ∀ i, c i ≤ 1) :
 nodes (seed r c (distance c)) ≤ 2196 * (m+2)^3 := by
 have e := Nat.le_trans (control r g) (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
 have z := rawBound r (direct c (distance c))
 have v := total (raw r (direct c (distance c)))
 have b := streamCost (M m) (docs (direct c (distance c)))
 rw [docsLen,directLength] at b
 have y := Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (distBound c h)))
 rw [mem,tapeV,cat,oa] at z
 have calc1 : 2*(27+2*(4+m*rowBound m)+(282+42*M m)*((m+1)*(3*m))+18*(M m+2)) ≤
     2196*(m+2)^3 := by
   unfold rowBound M
   grind
 unfold seed Stride.encode
 omega

theorem rmSize (P : Program n k) (q : Fin n) (x : Store k) (h : ∀ i, x i=0) :
 nodes (small P (q,x)) ≤ 2196*((program P).length+2)^3 := by
 apply bound _ (shrink _ _ (rowShort P))
 · simp [packRows]
 · intro i
   simp only [Function.comp_apply,RM.view,flag]
   cases watch P _ <;> simp [h] <;> split <;> omega
#print axioms rmSize

open Tape
def expense (T : TM n) (l : Lab n) :=
 match instruction T l with
 | .halt => 0
 | .inc _ _ => 1
 | .test _ _ _ => 2
theorem rows (T : TM n) :
 (program (prog T)).length = ((Tape.labels n).map (expense T)).sum := by
 have b (l : List (Fin (Tape.size n))) :
    (l.flatMap (RM.row (prog T))).length =
    ((l.map (Tape.labels n).get).map (expense T)).sum := by
   induction l with
   | nil => rfl
   | cons i l ih =>
     simp only [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
     unfold RM.row prog expense
     cases instruction T ((Tape.labels n).get i) <;> rfl
 have u : (List.finRange (Tape.size n)).map (Tape.labels n).get = Tape.labels n := by
   apply List.ext_getElem
   · simp [Tape.size]
   · intro i a b; simp
 rw [program,b,u]
theorem group (T : TM n) (q : Fin n) (r w : Bool) :
 ((List.finRange 11).map fun i => expense T (q,r,w,i)).sum ≤ 17 := by
 have e : expense T (q,r,w,0) ≤ 2 := by unfold expense; split <;> decide
 change expense T (q,r,w,0) + (2+(1+(1+(2+(1+(2+(2+(1+(2+(1+0)))))))))) ≤ 17
 omega
theorem maximum (T : TM n) : (program (prog T)).length ≤ 68*n := by
 rw [rows]
 let f := fun q : Fin n => [false,true].flatMap fun r =>
    [false,true].flatMap fun w => (List.finRange 11).map fun i => (q,r,w,i)
 have b (l : List (Fin n)) :
    ((l.flatMap f).map (expense T)).sum ≤ 68*l.length := by
   induction l with
   | nil => simp
   | cons q l ih =>
     have u : ((f q).map (expense T)).sum ≤ 68 := by
       simp only [f,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,List.map_map,Function.comp_def]
       have := group T q true true
       have := group T q true false
       have := group T q false true
       have := group T q false false
       omega
     rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.mul_succ]; omega
 simpa [Tape.labels,f] using b (List.finRange n)

def tapeSeed (T : TM n) (q : Fin n) (x : List Bool) :=
 small (prog (Loader.extend T q x)) (boundary (Loader.blank n x))
theorem improved (T : TM n) (q : Fin n) (x : List Bool) :
 let a := tapeSeed T q x
 let R := stops T (Contract.input q x)
 nodes a ≤ 2196*(68*(n+x.length+1)+2)^3 ∧
 (R ↔ ∃ i y, Bare.orbit a i = some y ∧ Bare.D y = .yes) ∧
 (R ↔ ∃ i y, LeftmostH.iter a i = some y ∧ Bare.D y = .yes) ∧
 (R ↔ ∃ y, Free.Path a y ∧ Bare.D y = .yes) := by
 let U := Loader.extend T q x
 let v := boundary (Loader.blank n x)
 have g := rmSize (prog U) v.1 v.2 (by intro i; simp [v,boundary,Loader.blank,reg,number])
 have h := maximum U
 have a := (Loader.U4 T q x)
 simp only [← Contract.yes] at a
 have b := (a.trans (Bare.U4 (prog U) v).symm).trans (rm (prog U) v)
 exact ⟨Nat.le_trans g (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)),
   b,b.trans (LeftmostH.equivalence _),b.trans (Free.arbitrary _).symm⟩
#print axioms improved
#check improved
end Pack