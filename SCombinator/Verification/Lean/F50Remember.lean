import F50History

/- Read either the whole finite column or a prefix known to be
   productive. The two end lists have bounded lengths 2 and 6. -/
namespace Fixed50.Histories
open Bare Bare.Tree Relay Free
open Fixed50.Returns (pair call)
open Fixed50.Horizon (fifth tiny)
open Contract (chain)
open Relay.Fibre (Live)
open Growth (leaves)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b x y : Tree} {p q l r : List Tree} {i j : Nat} {Q : Type}

theorem leavesFirst (l : List Tree) :
    ∃ k r, l=List.replicate k S ++ r ∧
      (r=[] ∨ ∃ x t, r=x::t ∧ x ≠ S) := by
  induction l with
  | nil => exact ⟨0,[],rfl,.inl rfl⟩
  | cons x l ih =>
    cases x with
    | app a b => exact ⟨0,_,rfl,.inr ⟨_,_,rfl,by intro h; cases h⟩⟩
    | S =>
      obtain ⟨k,r,e,g⟩ := ih
      exact ⟨k+1,r,congrArg (List.cons S) e,g⟩

theorem five (l : List Tree) :
    ∃ q r, l=q++r ∧ q.length≤5 ∧ (r=[] ∨ 4<q.length) := by
  refine ⟨l.take 5,l.drop 5,(List.take_append_drop 5 l).symm,?_,?_⟩
  · rw [List.length_take];omega
  · by_cases h : l.length ≤ 5
    · exact .inl (List.drop_eq_nil_of_le h)
    · exact .inr (by rw [List.length_take];omega)

theorem cut (l : List Tree) :
    ∃ p k q r, l=pad p k q ++ r ∧ p.length≤2 ∧ q.length≤6 ∧
      (r=[] ∨ Live (chain S (pad p k q))) := by
  cases l with
  | nil => exact ⟨[],0,[],[],rfl,by decide,by decide,.inl rfl⟩
  | cons a l =>
    cases l with
    | nil => exact ⟨[a],0,[],[],rfl,by simp,by decide,.inl rfl⟩
    | cons b l =>
      by_cases h : a=S
      · subst a
        obtain ⟨k,q,rfl,e⟩ := leavesFirst l
        rcases e with rfl|⟨x,t,rfl,u⟩
        · exact ⟨[S,b],k,[],[],by simp [pad],by simp,by decide,.inl rfl⟩
        · obtain ⟨q,r,rfl,f,g⟩ := five t
          refine ⟨[S,b],k,x::q,r,by simp [pad],by simp,by simp only [List.length_cons];omega,?_⟩
          rcases g with d|d
          · exact .inl d
          · exact .inr (later k u d b)
      · obtain ⟨q,r,rfl,f,g⟩ := five l
        refine ⟨[a,b],0,q,r,rfl,by simp,by omega,?_⟩
        exact g.imp_right (fun d => fifth (b:=b) h d)

theorem pieces (l : List Tree) :
    ∃ p k q r, l=pad p k q ++ r ∧ p.length≤2 ∧ q.length≤6 ∧
      p ⊆ l ∧ q ⊆ l ∧ k ≤ l.length ∧ (r=[] ∨ Live (chain S (pad p k q))) := by
  obtain ⟨p,k,q,r,rfl,u,v,g⟩ := cut l
  refine ⟨p,k,q,r,rfl,u,v,?_,?_,?_,g⟩
  · intro x h
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inl h)))))
  · intro x h
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))
  · simp only [pad,List.length_append,List.length_replicate];omega

#print axioms Fixed50.Histories.leavesFirst
#print axioms Fixed50.Histories.five
#print axioms Fixed50.Histories.cut
#print axioms Fixed50.Histories.pieces
end Fixed50.Histories
