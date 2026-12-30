import F50Atlas

/- An information bound. Neither the encoder nor the postprocessing
   of a complete history is assumed to be effective or causal. -/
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

abbrev Message := List Bool

def messages : Nat → List Message
  | 0 => [[]]
  | n+1 => (messages n).map (List.cons false) ++ (messages n).map (List.cons true)

theorem prepend (b : Bool) {L : List Message} (h : L.Nodup) :
    (L.map (List.cons b)).Nodup := by
  induction L with
  | nil => simp
  | cons w t ih =>
    obtain ⟨e,f⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih f⟩
    intro g
    obtain ⟨v,u,d⟩ := List.mem_map.mp g
    exact e ((List.cons.inj d).2 ▸ u)

theorem binary (n : Nat) :
    (messages n).length=2^n ∧ (messages n).Nodup ∧ ∀ w ∈ messages n, w.length=n := by
  induction n with
  | zero => simp [messages]
  | succ n ih =>
    obtain ⟨len,nd,l⟩ := ih
    rw [messages]
    refine ⟨?_,List.nodup_append.mpr ⟨prepend false nd,prepend true nd,?_⟩,?_⟩
    · simp [len,Nat.pow_succ,Nat.mul_two]
    · intro a h b g
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp g
      intro e
      cases e
    · intro w e
      rcases List.mem_append.mp e with f|f
      · obtain ⟨t,h,rfl⟩ := List.mem_map.mp f
        rw [List.length_cons,l t h]
      · obtain ⟨t,h,rfl⟩ := List.mem_map.mp f
        rw [List.length_cons,l t h]

theorem count {α : Type} (n : Nat) (f : α → Message) (r : List α)
    (h : ∀ w : Message, w.length=n → ∃ t ∈ r, f t=w) :
    2^n ≤ r.length := by
  obtain ⟨e,g,u⟩ := binary n
  have v : messages n ⊆ r.map f := fun w b => List.mem_map.mpr (h w (u w b))
  have a := g.length_le_of_subset v
  rwa [List.length_map,e] at a

theorem shiftBound (m N : Nat) : m+N+1 ≤ (N+1)*(m+1) := by
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

variable [DecidableEq Q]

theorem linear (A : Reader Q) (E : List Q) (h : ∀ x, x ∈ E)
    (U : Tree) (L : List Tree) :
    ∃ K : Nat, ∀ N : Nat, ∃ d : List (Trace Q), d.length ≤ (N+1)*K ∧
      ∀ l : List Tree, l ⊆ L → l.length ≤ N → seen A (chain U l) ∈ d := by
  let base := args U []
  let pool := base ++ L
  let width := (patterns pool E).length
  refine ⟨(base.length+1)*width,?_⟩
  intro N
  refine ⟨atlas A pool E (base.length+N),?_,?_⟩
  · rw [entries,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right width (shiftBound _ _)
  · intro l a b
    have e : chain S (base ++ l)=chain U l := by
      rw [← Growth.cat]
      exact congrArg (fun t => chain t l) (show chain S base=U from Contract.build U [])
    rw [← e]
    apply covered A E h
    · intro x f
      rcases List.mem_append.mp f with t|t
      · exact List.mem_append.mpr (.inl t)
      · exact List.mem_append.mpr (.inr (a t))
    · rw [List.length_append];omega

theorem identityBound (A : Reader Q) (E : List Q) (h : ∀ x, x ∈ E)
    (U : Tree) (L : List Tree) :
    ∃ K : Nat, ∀ (n N : Nat) (enc : Message → List Tree) (read : Trace Q → Message),
      (∀ w, w.length=n → enc w ⊆ L ∧ (enc w).length ≤ N ∧
        read (seen A (chain U (enc w)))=w) → 2^n ≤ (N+1)*K := by
  obtain ⟨K,j⟩ := linear A E h U L
  refine ⟨K,?_⟩
  intro n N enc read d
  obtain ⟨r,g,v⟩ := j N
  refine Nat.le_trans (count n read r ?_) g
  intro w b
  obtain ⟨u,i,t⟩ := d w b
  exact ⟨_,v _ u i,t⟩

#print axioms Fixed50.Histories.prepend
#print axioms Fixed50.Histories.binary
#print axioms Fixed50.Histories.count
#print axioms Fixed50.Histories.shiftBound
#print axioms Fixed50.Histories.linear
#print axioms Fixed50.Histories.identityBound
end Fixed50.Histories
