import RelayMaterial

/- On the promised cone the local fuel can be raised until an answer
   arrives. An outer none denotes exhaustion, some none a silent case.
   No table, canonical witnesses or term patch is used by the reader. -/
namespace Relay.Early
open Bare Bare.Tree Free
open Look (scan arms)
open Contract (chain)
open Service (duo Laws extra)
open Fibre (Live)
open Blocks (Version)
open SignalPath (Node)
open Search (Bits)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {v : Version} {x y z a b d t : Tree} {r l k : List Tree}
  {n : Nat} {p : Fin n} {M : ROM.Machine n} {i : Bool} {c : Tape.Cfg n}
  {u w : Bits} {ids js : List Nat} {P : Tree → Prop}

open Look (Label spot walk terminal)
variable {j m : Nat} {s : Bits} {z' : Option (Label n)}

def first (k : Nat) (x : Tree) : Option Tree :=
  (search k x).map (fun y => if (arms (scan y).2).isSome then y else x)

def watch (p : Fin n) (k : Nat) : Bits → Tape.Cfg n → Tree → Option (Option (Label n))
  | [],c,_ => some (some (c,none))
  | i::s,c,x =>
    match arms (scan x).2 with
    | none => some none
    | some (a,b) =>
      (first k (bif i then b else a)).bind (fun y =>
        match spot p c y with
        | none => some none
        | some (.inl w) => some (terminal c w s)
        | some (.inr d) => watch p k s d y)

def localRead (p : Fin n) (k : Nat) (x : Tree) (c : Tape.Cfg n) (s : Bits) :=
  (first k x).bind (watch p k s c)

theorem searchMore (e : search j x=some y) (h : j≤m) : search m x=some y := by
  induction j generalizing x m with
  | zero =>
    rw [search] at e
    split at e
    · contradiction
    · rename_i d
      cases m <;> rw [search,ite_eq_right d] <;> exact e
  | succ j ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [search] at e ⊢
      split at e
      · rename_i d
        rw [ite_eq_left d]
        cases g : H x with
        | none => rw [g] at e;contradiction
        | some a =>
          rw [g] at e
          exact ih (x:=a) e (Nat.le_of_succ_le_succ h)
      · rename_i d; rw [ite_eq_right d];exact e

theorem firstMore (e : first j x=some y) (h : j≤m) : first m x=some y := by
  unfold first at e ⊢
  cases t : search j x with
  | none => rw [t] at e;contradiction
  | some a => rw [t] at e;rw [searchMore t h];exact e

theorem watchMore (e : watch p j s c x=some z') (h : j≤m) : watch p m s c x=some z' := by
  induction s generalizing c x with
  | nil => exact e
  | cons i s ih =>
    rw [watch] at e ⊢
    cases t : arms (scan x).2 with
    | none => rw [t] at e;exact e
    | some v =>
      obtain ⟨a,b⟩ := v
      rw [t] at e
      dsimp only at e ⊢
      cases g : first j (bif i then b else a) with
      | none => rw [g] at e;contradiction
      | some a =>
        rw [g] at e
        rw [firstMore g h]
        simp only [Option.bind_some] at e ⊢
        cases u : spot p c a with
        | none => rw [u] at e;exact e
        | some b =>
          rw [u] at e
          cases b with
          | inl => exact e
          | inr => exact ih e

theorem readMore (e : localRead p j x c s=some z') (h : j≤m) : localRead p m x c s=some z' := by
  unfold localRead at e ⊢
  cases g : first j x with
  | none => rw [g] at e;contradiction
  | some a =>
    rw [g] at e
    rw [firstMore g h]
    exact watchMore (x:=a) (s:=s) (p:=p) (c:=c) e h

theorem idle (g : Seek x y) (e : arms (scan y).2=none) : arms (scan x).2=none := by
  cases g with
  | stop => exact e
  | more h => rw [h.1];rfl

theorem Mount.spot (h : Mount x a b r) (d t : Tree) :
    Look.spot p c x=Look.spot p c (duo d t r) := by
  have f := h.2.2 _ (same r) a b
  rw [← h.1] at f
  have u := congrArg Prod.snd f
  simp [Look.spot,h.2.2 _ (same r),u]

def Match (p : Fin n) (k : Nat) (x y : Tree) :=
  ∃ t, first k x=some t ∧ (∀ c, spot p c t=spot p c y) ∧
    ∀ c s, watch p k s c t=some (walk p s c y)

theorem Patch.aligned (h : Patch x y) (p : Fin n) : ∃ k, ∀ m ≥ k, Match p m x y := by
  induction h with
  | still s e =>
    obtain ⟨k,d⟩ := s.fuel
    refine ⟨k,fun m f => ⟨_,?_,fun _ => rfl,?_⟩⟩
    · simp [first,d m f,e]
    · intro c l
      cases l with
      | nil => rfl
      | cons => rw [watch,walk,idle s e]
  | @split x y a b d t r _ s f u w l q =>
    obtain ⟨i,o⟩ := s.fuel
    obtain ⟨j,l⟩ := l
    obtain ⟨k,q⟩ := q
    refine ⟨max i (max j k),?_⟩
    intro m g
    obtain ⟨a',i₁,i₂,i₃⟩ := l m (by omega)
    obtain ⟨b',j₁,j₂,j₃⟩ := q m (by omega)
    refine ⟨y,by simp [first,o m (by omega),f.read],fun _ => f.spot _ _,?_⟩
    intro c word
    cases word with
    | nil => rfl
    | cons h word =>
      rw [watch,walk,f.read,(f.change u.path w.path).1.read]
      cases h with
      | false =>
        simp only [Bool.cond_false,i₁,Option.bind_some,i₂]
        cases spot p c d with
        | none => rfl
        | some e => cases e with
          | inl => rfl
          | inr => exact i₃ _ _
      | true =>
        simp only [Bool.cond_true,j₁,Option.bind_some,j₂]
        cases spot p c t with
        | none => rfl
        | some e => cases e with
          | inl => rfl
          | inr => exact j₃ _ _

theorem Patch.adequate (h : Patch x y) (p : Fin n) :
    ∃ k, ∀ m ≥ k, ∀ c s, localRead p m x c s=some (walk p s c y) := by
  obtain ⟨k,f⟩ := h.aligned p
  refine ⟨k,?_⟩
  intro m g c s
  obtain ⟨_,a,_,d⟩ := f m g
  rw [localRead,a]
  exact d _ _

theorem Patch.exact (h : Patch x y) : (∃ k, localRead p k x c s=some z') ↔ walk p s c y=z' := by
  obtain ⟨m,f⟩ := h.adequate p
  constructor
  · rintro ⟨j,e⟩
    exact Option.some.inj ((f (max j m) (Nat.le_max_right _ _) c s).symm.trans
      (readMore e (Nat.le_max_left _ _)))
  · intro e; exact ⟨m,by rw [f m (le_refl _),e]⟩

#print axioms Relay.Early.searchMore
#print axioms Relay.Early.readMore
#print axioms Relay.Early.Mount.spot
#print axioms Relay.Early.Patch.aligned
#print axioms Relay.Early.Patch.adequate
#print axioms Relay.Early.Patch.exact
end Relay.Early
