import F50Rows

namespace Fixed50
open Relay
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
def channel (p z : Word) := Input.raw p ++ false::z
def start (p z : Word) := Config.load [] (channel p z)
def scan (p z : Word) := Config.run ⟨.scan,[],z,[],[],p,[]⟩
def keep (w : List Nat) := w.filter (fun j => decide (j ∈ Compile.marks))

/-- The state before and after each success has empty output. -/
inductive Quiet : Config → List Nat → Config → Prop where
  | nil (s : Config) : s.safe → s.out = [] → Quiet s [] s
  | cons {s t u : Config} {w : List Nat} (i : Nat) :
      s.safe → s.out = [] → i ≠ 8 → step s = some (i,t) → Quiet t w u → Quiet s (i::w) u
variable {s t u : Config} {l r : List Nat}
theorem Quiet.trans (a : Quiet s l t) (b : Quiet t r u) : Quiet s (l++r) u := by
  induction a with
  | nil => exact b
  | cons i f g e h _ ih => exact .cons i f g e h (ih b)
theorem Quiet.noBranch (a : Quiet s l t) : 8 ∉ l := by
  induction a with
  | nil => simp
  | cons i _ _ e _ _ ih => simp [Ne.symm e,ih]
theorem positive (p z : Word) : channel p z ≠ [] := by
  simp [channel]
theorem lengthChannel (p z : Word) :
    (channel p z).length = 2*p.length+1+z.length := by
  induction p with
  | nil => simp [channel,Input.raw,Nat.add_comm]
  | cons b p ih =>
    change (true::b::channel p z).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

def takeId (b : Bool) : Nat := bif b then 67 else 66
def giveId (b : Bool) : Nat := bif b then 52 else 51

theorem takeStep (y : Word) (b : Bool) (p z : Word) :
    step (.load y (channel (b::p) z)) =
      some (takeId b,.load (b::y) (channel p z)) := by
  have v := positive p z
  change step (.load y (true::b::channel p z)) = _
  cases e : channel p z with
  | nil => exact (v e).elim
  | cons c w => cases b <;> rfl

theorem readProgram (p y z : Word) :
    Quiet (.load y (channel p z)) (p.map takeId ++ [64])
      (.run (restore (p.reverse ++ y) z [])) := by
  induction p generalizing y with
  | nil =>
    exact .cons 64 (positive [] z) rfl (by decide) rfl (.nil _ True.intro rfl)
  | cons b p ih =>
    rw [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons _ (positive _ _) rfl (by cases b <;> decide) (takeStep y b p z) (ih _)

theorem restoreProgram (y z x : Word) :
    Quiet (.run (restore y z x)) (y.map giveId ++ [50]) (scan (y.reverse ++ x) z) := by
  induction y generalizing x with
  | nil => exact .cons 50 True.intro rfl (by decide) rfl (.nil _ True.intro rfl)
  | cons b y ih =>
    rw [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b
    · exact .cons 51 True.intro rfl (by decide) rfl (ih (false::x))
    · exact .cons 52 True.intro rfl (by decide) rfl (ih (true::x))

def preamble (p : Word) := (p.map takeId ++ [64]) ++ (p.reverse.map giveId ++ [50])
theorem filtered (p : Word) : keep (preamble p) = [50] := by
  have f (w : Word) : keep (w.map takeId) = [] := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases b <;> exact ih
  have g (w : Word) : keep (w.map giveId) = [] := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      cases b <;> exact ih
  have a := f p
  have b := g p.reverse
  unfold keep at a b ⊢
  rw [preamble,List.filter_append,List.filter_append,List.filter_append,a,b]
  rfl

theorem loading (p z : Word) :
    Quiet (start p z) (preamble p) (scan p z) ∧ (preamble p).length = 2*p.length+2 ∧
    keep (preamble p) = [50] ∧ 8 ∉ preamble p := by
  have g := readProgram p [] z
  rw [List.append_nil] at g
  have h := restoreProgram p.reverse z []
  rw [List.reverse_reverse,List.append_nil] at h
  have a := g.trans h
  refine ⟨a,?_,filtered p,a.noBranch⟩
  simp only [preamble,List.length_append,List.length_map,List.length_reverse,List.length_cons,List.length_nil]
  omega

variable {n : Nat}
def file (q : Fin n) (M : ROM.Machine n) := Cycle.image q M []
theorem launch (q : Fin n) (M : ROM.Machine n) (z : Word) :
    Quiet (start (file q M) z) (preamble (file q M))
      (.run (Rows.embed (Cycle.launch q M [] z))) := by
  exact (loading (file q M) z).1

#print axioms Fixed50.Quiet.trans
#print axioms Fixed50.Quiet.noBranch
#print axioms Fixed50.lengthChannel
#print axioms Fixed50.takeStep
#print axioms Fixed50.readProgram
#print axioms Fixed50.restoreProgram
#print axioms Fixed50.filtered
#print axioms Fixed50.loading
#print axioms Fixed50.launch
end Fixed50
