import ArticleControl

/- Scan the terminal tape once, reading the two-bit virtual framing
   until the first zero. Only offset 3 in each body cell is emitted.
   A missing last datum, when present, is an implicit zero. -/
namespace ArticlePeel
open ArticleNamed Fixed50 Relay ArticleControl
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
noncomputable section

def pick : Fin 30 → Word → Word
 | _, [] => []
 | i, a::x => (ArticleControl.output i a).toList ++ pick (tick i) x

theorem literal (x : Word) : pick 29 (LinearBridge.literal x) = x := by
  have b : pick 3 (x.flatMap LinearBridge.block)=x := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      rw [List.flatMap_cons]
      refine Eq.trans ?_ (congrArg (List.cons a) ih)
      cases a <;> rfl
  exact b

variable {n : Nat} (T : Tape.TM n) (q : Fin n)
def reading (i : Fin 30) (l r w : Word) : Pos (Key n) :=
  ⟨.out i,l,Input.raw r,w⟩
theorem stop (i : Fin 30) (l r w y : Word) (e : Tape.top r=false) :
    (∃ k, Runs (table T q) (reading i l r w) k y) ↔ y=w := by
  let c : Pos (Key n) := ⟨.test i,true::l,(Input.raw r).tail,w⟩
  have p : Path (table T q) (reading i l r w) c := by
    refine .next rfl ?_
    simp only [reading,move,Option.toList,List.append_nil]
    exact .done
  have a : get (table T q) c = none := by
    have d : Tape.top (Input.raw r).tail = false := by cases r <;> exact e
    simp [ArticleNamed.get,c,table,d]
  rw [p.iff]
  constructor
  · rintro ⟨_,u⟩
    cases u with
    | stop => rfl
    | more b _ => rw [a] at b;contradiction
  · rintro rfl
    exact ⟨_,.stop a⟩

theorem digit (i : Fin 30) (l r w : Word) :
    Path (table T q) (reading i l (true::r) w)
      (reading (tick i) (Tape.top r::true::true::true::l) r.tail
        (w++(ArticleControl.output i (Tape.top r)).toList)) := by
  cases r <;> simp only [reading]
  all_goals
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    refine .next rfl ?_
    simp only [move,Option.toList_none,List.append_nil,ite_true]
    exact .done

theorem read (r l w y : Word) (i : Fin 30) :
    (∃ k, Runs (table T q) (reading i l r w) k y) ↔
      y=w++pick i (LogProof.readTape r) := by
  generalize e : r.length = m
  induction m using Nat.strongRecOn generalizing l r w i with
  | ind m ih =>
    match r with
    | [] => simpa [LogProof.readTape,pick] using stop T q i l [] w y rfl
    | false::x => simpa [LogProof.readTape,pick] using stop T q i l (false::x) w y rfl
    | true::x =>
      rw [(digit T q i l x w).iff]
      have r : LogProof.readTape (true::x) = Tape.top x :: LogProof.readTape x.tail := by
        cases x <;> rfl
      rw [r,pick,← List.append_assoc]
      exact ih x.tail.length (by simp at e; simp;omega) _ _ _ _ rfl

end
end ArticlePeel
#print axioms ArticlePeel.literal
#print axioms ArticlePeel.read
