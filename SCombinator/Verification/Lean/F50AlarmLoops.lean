import F50AlarmAdapter
import F50FastPhase

/- Two artificial cycles on the unrestricted binary input language.
   They provide every finite sequence of paid bits at raw state 1. -/
namespace Fixed50.AlarmAdapter
open Fixed50.AlarmRank (Base go code)
open Fixed50.AlarmMealy (Machine Same Reached run finish Bits table)
open Fixed50.FastPhase (motif loop)
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {α : Type}

def one := (motif++[true]) ++ (motif.drop 1 ++ [true]) ++ (motif.drop 1 ++ [false])
def encode (b : Bool) := if b then one else loop
theorem two :
    finish table AlarmRank.start one=AlarmRank.start ∧ run table AlarmRank.start one=List.replicate 48 0 ++ [2] := by
  constructor
  · apply Subtype.ext; rfl'
  · rfl'

theorem resets (b : Bool) :
    ∃ n, finish table AlarmRank.start (encode b)=AlarmRank.start ∧
      run table AlarmRank.start (encode b)=List.replicate n 0 ++ [digit b] := by
  cases b
  · exact ⟨32,FastPhase.cycle⟩
  · exact ⟨48,two⟩

def phases (a : Filter α) : Machine α :=
  ⟨fun i b => (a.act i (digit b)).1, fun i b => (a.act i (digit b)).2⟩

theorem single (a : Filter α) (w : Bits) (i : α) (r : Base) (c n : Nat)
    (p : finish table r w=AlarmRank.start) (h : run table r w=List.replicate n 0 ++ [c]) :
    finish (product a) (r,i) w=(AlarmRank.start,(a.act i c).1) ∧
    run (product a) (r,i) w=(a.act i c).2 := by
  induction w generalizing r n with
  | nil =>
    cases n <;> simp [run,List.replicate_succ] at h
  | cons b w ih =>
    change code r.val b :: run table (go r b) w = _ at h
    change finish table (go r b) w=AlarmRank.start at p
    have nonempty (q : Base) (s : Bits) (e : run table q s=[]) : s=[] := by
      cases s with
      | nil => rfl
      | cons d t => change code q.val d :: _ = [] at e; cases e
    cases n with
    | zero =>
      obtain ⟨e,g⟩ := List.cons.inj h
      have u := nonempty _ _ g
      subst w
      change go r b=AlarmRank.start at p
      simp only [run,finish,product,p,e,List.append_nil,and_self]
    | succ n =>
      rw [List.replicate_succ,List.cons_append] at h
      obtain ⟨e,g⟩ := List.cons.inj h
      have k := ih (r:=go r b) (n:=n) p g
      rw [finish,run]
      simp only [product,e,a.off,List.nil_append]
      exact k

theorem spells (a : Filter α) (i : α) (v : Bits) :
    finish (product a) (AlarmRank.start,i) (v.flatMap encode)=(AlarmRank.start,finish (phases a) i v) ∧
    run (product a) (AlarmRank.start,i) (v.flatMap encode)=run (phases a) i v := by
  induction v generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨n,k,t⟩ := resets b
    obtain ⟨m,e⟩ := single a _ i _ _ n k t
    obtain ⟨r,s⟩ := AlarmMealy.cat (product a) (AlarmRank.start,i) (encode b) (w.flatMap encode)
    rw [List.flatMap_cons,r,s,m,e,run,finish]
    obtain ⟨l,d⟩ := ih (a.act i (digit b)).1
    exact ⟨l,congrArg (List.append (a.act i (digit b)).2) d⟩

theorem lift (a : Filter α) (reach : ∀ i, Reached (phases a) a.initial i)
    (separate : ∀ i j, Same (phases a) i j → i=j) : Full a := by
  constructor
  · intro i
    obtain ⟨v,e⟩ := reach i
    exact ⟨v.flatMap encode,(spells a _ _).1.trans (congrArg (Prod.mk AlarmRank.start) e)⟩
  · intro i j h
    apply separate
    intro w
    exact (spells a i w).2.symm.trans ((h _).trans (spells a j w).2)
end

#print axioms Fixed50.AlarmAdapter.two
#print axioms Fixed50.AlarmAdapter.resets
#print axioms Fixed50.AlarmAdapter.single
#print axioms Fixed50.AlarmAdapter.spells
#print axioms Fixed50.AlarmAdapter.lift
end Fixed50.AlarmAdapter
