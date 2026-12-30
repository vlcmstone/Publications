import RelayShapeCode

/- A column lists fields from the head outward. Their messages are
   read in the reverse order, including for the omitted fields. -/
namespace Relay.Column
set_option maxHeartbeats 1500000
variable {α β : Type} {d k B : Nat} {xs ys : List α}

def cat (B : Nat) (a b : List Nat) := (a++b).take B

theorem clipCat (B : Nat) (a b : List Nat) :
    cat B (a.take B) (b.take B)=(a++b).take B := by
  unfold cat
  rw [List.take_append,List.take_append (l₁:=a) (l₂:=b),List.take_take,
     List.take_take,List.length_take]
  rw [show B-min B a.length=B-a.length by omega,
      Nat.min_self, Nat.min_eq_left (Nat.sub_le B a.length)]

def read (emit : α → Option Nat) (l : List α) :=
  (l.flatMap (fun x => (emit x).toList)).reverse

theorem readAppend (emit : α → Option Nat) (l r : List α) :
    read emit (l++r)=read emit r++read emit l := by
  simp [read]

structure Slice (α : Type) where
  front : List α
  old : List Nat

def take (emit : α → Option Nat) (k B : Nat) (xs : List α) : Slice α :=
  ⟨xs.take k,(read emit (xs.drop k)).take B⟩

def after (emit : α → Option Nat) (B i : Nat) (s : Slice α) :=
  cat B s.old ((read emit (s.front.drop i)).take B)

def add (emit : α → Option Nat) (k B : Nat) (a b : Slice α) : Slice α :=
  let i := k-a.front.length
  ⟨a.front ++ b.front.take i,cat B (after emit B i b) a.old⟩

def lower (emit : α → Option Nat) (d B : Nat) (a : Slice α) : Slice α :=
  ⟨a.front.take d,after emit B d a⟩

theorem splitDrop (l : List α) (h : d≤k) :
    (l.take k).drop d ++ l.drop k = l.drop d := by
  by_cases e : k≤l.length
  · have j := congrArg (List.drop d) (List.take_append_drop k l)
    rw [List.drop_append_of_le_length (by rw [List.length_take];omega)] at j
    exact j
  · rw [List.take_of_length_le (by omega),List.drop_eq_nil_of_le (i:=k) (by omega),List.append_nil]

theorem afterTake (emit : α → Option Nat) (h : d≤k) (xs : List α) :
    after emit B d (take emit k B xs)=(read emit (xs.drop d)).take B := by
  unfold after take
  dsimp only
  rw [clipCat,← readAppend,splitDrop xs h]

theorem append (emit : α → Option Nat) (k B : Nat) (xs ys : List α) :
    add emit k B (take emit k B xs) (take emit k B ys)=take emit k B (xs++ys) := by
  unfold add
  have t : k-(take emit k B xs).front.length=k-xs.length := by
    simp only [take,List.length_take]
    omega
  dsimp only
  rw [t,afterTake emit (by omega)]
  simp only [take,List.take_take,Nat.min_eq_left (Nat.sub_le k xs.length),clipCat,
    List.take_append,List.drop_append,readAppend]

theorem restrict (emit : α → Option Nat) (h : d≤k) (xs : List α) :
    lower emit d B (take emit k B xs)=take emit d B xs := by
  unfold lower
  rw [afterTake emit h]
  simp only [take,List.take_take,Nat.min_eq_left h]

theorem recode {a : α → Option Nat} {b : β → Option Nat}
    (f : α → β) (g : ∀ t, b (f t)=a t) (l : List α) :
    take b k B (l.map f) = ⟨(take a k B l).front.map f,(take a k B l).old⟩ := by
  simp [take,← List.map_take,← List.map_drop,read,List.flatMap_map,g]

#print axioms Relay.Column.clipCat
#print axioms Relay.Column.splitDrop
#print axioms Relay.Column.afterTake
#print axioms Relay.Column.append
#print axioms Relay.Column.restrict
#print axioms Relay.Column.recode
end Relay.Column
