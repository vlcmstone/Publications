import ArticleProducer

/- Uniqueness for the concrete producer alphabet, including silence, destination
   zero and empty input.  No interpretation of the packed machine is needed. -/
namespace ArticleSyntax
open ArticleProducer Relay Fixed50
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat}

theorem unary {k l : Nat} {u v : Word}
    (e : List.replicate k true ++ false::u = List.replicate l true ++ false::v) :
    k=l ∧ u=v := by
  induction k generalizing l with
  | zero => cases l <;> simp_all [List.replicate_succ]
  | succ k ih =>
    cases l with
    | zero => simp [List.replicate_succ] at e
    | succ l =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at e
      exact ⟨congrArg Nat.succ (ih e).1,(ih e).2⟩

theorem suffix {a : Option (Action n)} {b : Option (Action m)} {u v : Word}
    (e : record a ++ u = record b ++ v) : u=v := by
  cases a <;> cases b <;> simp [record] at e
  · exact e
  · exact (unary e.2.2.2.2).2

theorem unique {a b : Option (Action n)} (e : record a=record b) : a=b := by
  cases a with
  | none => cases b <;> simp_all [record]
  | some a =>
    cases b with
    | none => simp [record] at e
    | some b =>
      obtain ⟨w,d,f,q⟩ := a
      obtain ⟨z,k,g,t⟩ := b
      simp only [record,List.cons_append,List.nil_append,List.cons.injEq,true_and] at e
      obtain ⟨rfl,rfl,en,eb,h⟩ := e
      have dest : q=t := Fin.ext (unary (u:=[]) (v:=[]) h).1
      subst t
      cases f <;> cases g <;> simp_all

def entries (P : Program n) (l : List (Fin (n+1))) :=
  l.flatMap fun i => record (P i false) ++ record (P i true)

theorem nonzero (P : Program n) (i : Fin (n+1)) (l : List (Fin (n+1))) :
    entries P (i::l) ≠ [] := by
  unfold entries
  rw [List.flatMap_cons]
  cases P i false <;> simp [record]

theorem count {P : Program n} {Q : Program m} {l : List (Fin (n+1))} {r : List (Fin (m+1))}
    (e : entries P l = entries Q r) : l.length=r.length := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons j r => exact False.elim (nonzero Q j r e.symm)
  | cons i l ih =>
    cases r with
    | nil => exact False.elim (nonzero P i l e)
    | cons j r =>
      simp only [entries,List.flatMap_cons,List.append_assoc] at e
      exact congrArg Nat.succ (ih (suffix (suffix e)))

theorem all {P Q : Program n} {l : List (Fin (n+1))}
    (e : entries P l=entries Q l) : ∀ i ∈ l, ∀ b, P i b = Q i b := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [entries,List.flatMap_cons,List.append_assoc] at e
    have r := suffix e
    have s := suffix r
    intro j h
    rcases List.mem_cons.mp h with h|h
    · subst j
      have low := unique (List.append_cancel_right (e.trans (congrArg (fun z => record (Q i false) ++ z) r.symm)))
      have high := unique (List.append_cancel_right (r.trans (congrArg (fun z => record (Q i true) ++ z) s.symm)))
      intro b
      cases b
      · exact low
      · exact high
    · exact ih s j h

theorem unambiguous {P : Program n} {Q : Program m} (e : code P=code Q) :
    n=m ∧ HEq P Q := by
  have a : entries P (List.finRange _) = entries Q (List.finRange _) :=
    List.append_cancel_right e
  have k := count a
  simp only [List.length_finRange,Nat.succ.injEq] at k
  subst m
  have equal : P=Q := funext fun i => funext (all a i (List.mem_finRange i))
  exact ⟨rfl,heq_of_eq equal⟩

theorem output {v x y z : Word} (r : Halts v x y) (t : Halts v x z) : y=z := by
  obtain ⟨n,P,rfl,p⟩ := r
  obtain ⟨m,Q,q,s⟩ := t
  obtain ⟨k,u⟩ := unambiguous q
  subst m
  cases eq_of_heq u
  exact ArticleProducer.unique p s

def small : Program 1 := fun q b =>
  if q=0 ∧ b=false then some ⟨true,true,some true,1⟩ else none

theorem sectionSeven :
    code small = [true,true,true,true,true,true,false,false,false,false,true] ∧
    Halts (code small) [] [true] := by
  refine ⟨rfl,1,small,rfl,?_⟩
  exact .more (a:=⟨true,true,some true,1⟩) rfl (.stop rfl)
end ArticleSyntax
#print axioms ArticleSyntax.unary
#print axioms ArticleSyntax.suffix
#print axioms ArticleSyntax.unique
#print axioms ArticleSyntax.unambiguous
#print axioms ArticleSyntax.output
#print axioms ArticleSyntax.sectionSeven
