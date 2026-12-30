import F50Columns
import F50Initial

/- Logical width is measured in B requests, not in trees or in ticks.
   The same induction works for the root and every later writer. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input Physical Boundaries
open Machine (Eval)
open Segment (Seg)
open Digits (Skip)
open Packets (a b Packet rawPacket)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {p : Phase} {i : Line} {t : List Line} {x w y : List Tree}
variable {gap j n : Nat}

def Present (p : Phase) (i : Line) (w : List Tree) (j : Nat) :=
  if i.phase=p then Reach w j (off p i.lane) (demand i) else Silent w j

theorem Present.before (g : Present p i w j) (h : Skip x n) :
    Present p i (x++w) (n+j) := by
  unfold Present at *
  split at g <;> rename_i f
  · rw [ite_eq_left f]
    exact g.before h
  · rw [ite_eq_right f]
    exact g.before h

def Index (p : Phase) (gap : Nat) (t : List Line) (w : List Tree) :=
  Skip w (gap + t.length) ∧ (∀ j, j<gap → Silent w j) ∧
  ∀ {a : List Line} {i : Line} {b : List Line},
    t = a ++ i::b → Present p i w (gap + a.length)

theorem inactive (h : i.phase≠p) (g : Index p (gap+1) t w) :
    Index p gap (i::t) w := by
  refine ⟨?_,fun j k => g.2.1 j (by omega),?_⟩
  · rw [List.length_cons,show gap+(t.length+1)=gap+1+t.length by omega]
    exact g.1
  intro a z b e
  cases a with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [Present,ite_eq_right h]
    exact g.2.1 _ (by simp)
  | cons q a =>
    simp only [List.cons_append,List.cons.injEq] at e
    rw [List.length_cons,show gap+(a.length+1)=gap+1+a.length by omega]
    exact g.2.2 e.2

theorem active (h : i.phase=p) (f : Blank gap x)
    (k : j ≤ (ask i n gap).pre-1) (g : Index p 0 t w) (r : n+(i::t).length=rows.length) :
    Index p gap (i::t) (x ++ (core (ask i n gap) j ++ w)) := by
  let z := core (ask i n gap) j
  have v := guardValid i n gap
  have a0 : Skip z 1 := v.bypass k
  have a1 : Skip w t.length := by simpa only [Nat.zero_add] using g.1
  have a2 : Reach z 0 (t.length+off p i.lane) (demand i) := by
    apply v.reach k
    change rows.length - n - 1 + off i.phase i.lane + 1 = 0+1+0+(t.length + off p i.lane)
    rw [h]
    rw [List.length_cons] at r
    omega
  refine ⟨?_,fun j k => (f.silent j k).after _,?_⟩
  · rw [List.length_cons,Nat.add_comm t.length 1]
    exact Digits.skipBoth f.skip (Digits.skipBoth a0 a1)
  intro a q b e
  cases a with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [Present,ite_eq_left h]
    exact (a2.after a1).before f.skip
  | cons s a =>
    simp only [List.cons_append,List.cons.injEq] at e
    have d := ((g.2.2 e.2).before a0).before f.skip
    rw [List.length_cons]
    simpa only [Nat.zero_add,Nat.one_add] using d

theorem table (f : Sheet (guards p n gap t).1 w) (g : Blank (guards p n gap t).2 y)
    (r : n+t.length=rows.length) : Index p gap t (w++y) := by
  induction t generalizing n gap w with
  | nil =>
    cases f
    change Blank gap y at g
    refine ⟨g.skip,fun j k => g.silent j k,?_⟩
    intro a i b e
    have t := congrArg List.length e
    simp at t
  | cons i t ih =>
    rw [guards] at f g
    have a1 : n+1+t.length=rows.length := by rw [List.length_cons] at r; omega
    by_cases h : i.phase=p
    · rw [ite_eq_left h] at f g
      cases f with
      | @cons _ _ x v j q e a =>
        rw [List.append_assoc,List.append_assoc]
        exact active h q e (ih a g a1) r
    · rw [ite_eq_right h] at f g
      exact inactive h (ih f g a1)

theorem early {a : List Line} (k : rows = a ++ i::t) (h : i.probe=0) :
    0 < a.length := by
  cases a with
  | cons => simp
  | nil =>
    have x : (rows.head?).map Line.probe ≠ some 0 := by decide
    rw [k] at x
    exact False.elim (x (by simp [h]))

theorem initialSheet : Index .load 0 rows Initial.headPart := by
  have h : ∀ p ∈ (guards .load 0 0 rows).1, 0<p.pre := by
    suffices ∀ (t : List Line) (n gap : Nat), ∀ p ∈ (guards .load n gap t).1, 0<p.pre from
      this rows 0 0
    intro t
    induction t with
    | nil => intro _ _ _ e; cases e
    | cons i t ih =>
      intro n gap
      rw [guards]
      split
      · intro p e
        rcases List.mem_cons.mp e with rfl|e
        · exact Nat.succ_pos _
        · exact ih _ _ _ e
      · exact ih _ _
  have last : (guards .load 0 0 rows).2 = 46 := by rfl'
  exact table (raw h) (by rw [last]; exact (literals 46).1) (Nat.zero_add _)

theorem initialQuestions : Questions .load Initial.headPart Initial.toLane := by
  intro a i t h g
  have k := early h g
  have q := initialSheet.2.2 h
  rw [Nat.zero_add,Present] at q
  dsimp only
  rw [position h]
  split at q <;> rename_i f
  · rw [ite_eq_left f]
    intro l r d o u
    apply initiate g k
    have v := q (B::l) r (by
      change Eval A ((addr (off .load i.lane)++demand i)++(B::l)) r d o
      rw [List.append_assoc,show demand i ++ B::l = testAt i ++ l by
        rw [← tested i (by rw [h]; simp),List.append_assoc]; rfl,← List.append_assoc]
      exact u)
    change Eval A ((b a.length ++ [G]) ++ B::l) (Initial.headPart++r) d o at v
    rw [List.append_assoc] at v ⊢
    exact v
  · rw [ite_eq_right f]
    exact reject g k q

#print axioms Fixed50.Reserves.table
#print axioms Fixed50.Reserves.initialSheet
#print axioms Fixed50.Reserves.initialQuestions
end Fixed50.Reserves
