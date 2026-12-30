import RelayColumnSlice

/- A step consumes three fields and puts at least two back. Even if
   the omitted word is empty, the horizon still drops by exactly one. -/
namespace Relay.Column
set_option maxHeartbeats 1600000
variable {α β : Type} {d k B j : Nat} {xs ys : List α} {x f g : α}

theorem fields (emit : α → Option Nat) (f g x : α) (r : List α) :
    take emit (j+3) B (f::g::x::r) =
      ⟨f::g::x::r.take j,(read emit (r.drop j)).take B⟩ := by
  rfl

theorem underflow (emit : α → Option Nat) (l : List α) :
    (take emit (j+3) B l).front.length < 3 ↔ l.length < 3 := by
  rw [take,List.length_take]
  omega

def returnTwo (x v : α) (rest : List α) (old : List Nat) : Slice α :=
  ⟨x::v::rest,old⟩

theorem suffix (emit : α → Option Nat) (x v : α) (r : List α) :
    returnTwo x v (r.take j) ((read emit (r.drop j)).take B) =
      take emit (j+2) B (x::v::r) := by
  rfl

def splice (emit : α → Option Nat) (j B : Nat) (inside : Slice α)
    (x v : α) (rest : List α) (old : List Nat) :=
  add emit (j+2) B inside (returnTwo x v rest old)

theorem exactStep (emit : α → Option Nat) (j B : Nat) (left : List α) (x v : α) (r : List α) :
    splice emit j B (take emit (j+2) B left) x v (r.take j) ((read emit (r.drop j)).take B) =
      take emit (j+2) B (left++x::v::r) := by
  unfold splice
  rw [suffix,append]

theorem totalMessage (emit : α → Option Nat) (l : List α) :
    after emit B 0 (take emit k B l)=(read emit l).take B := by
  rw [afterTake emit (Nat.zero_le k),List.drop_zero]

theorem recodeStep {e : α → Option Nat} {b : β → Option Nat}
    (c : α → β) (g : ∀ t, b (c t)=e t) (l : List α) (x v : α) (r : List α) :
    splice b j B (take b (j+2) B (l.map c)) (c x) (c v)
        ((r.take j).map c) ((read e (r.drop j)).take B) =
      take b (j+2) B ((l++x::v::r).map c) := by
  have t := recode (k:=j) (B:=B) c g r
  have a := congrArg Slice.front t
  have u := congrArg Slice.old t
  change (r.map c).take j=(r.take j).map c at a
  change (read b ((r.map c).drop j)).take B=(read e (r.drop j)).take B at u
  rw [← a,← u,exactStep,List.map_append,List.map_cons,List.map_cons]

theorem twentyOne (emit : α → Option Nat) (left : List α) (f g x v : α) (r : List α) :
    let t := take emit 21 B (f::g::x::r)
    splice emit 18 B (take emit 20 B left) x v (t.front.drop 3) t.old =
      take emit 20 B (left++x::v::r) :=
  exactStep emit 18 B left x v r

#print axioms Relay.Column.fields
#print axioms Relay.Column.underflow
#print axioms Relay.Column.exactStep
#print axioms Relay.Column.totalMessage
#print axioms Relay.Column.recodeStep
#print axioms Relay.Column.twentyOne
end Relay.Column
