import F50CellLag

/- The physical grammar is unnecessary for this property of the raw
   machine. On every input, a validation ends the useful output, so a
   native interpreter may stop reading immediately on code 3. -/
namespace Fixed50.Finalizer
open Bare Relay
open Relay.Product (unit small)
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def edge (q : Nat) (b : Bool) :=
  decide (unit small q b % 4 = 3 → unit small q b / 4 = 104)
def check : Nat → Bool
  | 0 => true
  | q+1 => check q && edge (q+1) false && edge (q+1) true

theorem finite : check 106=true := by rfl'

theorem target (q : Nat) (lo : 0<q) (hi : q≤106) (b : Bool)
    (h : unit small q b % 4=3) : unit small q b / 4=104 := by
  have aux (n : Nat) (v : check n=true) (l : q≤n) : edge q b=true := by
    induction n with
    | zero => omega
    | succ k ih =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
      by_cases d : q=k+1
      · rw [d]; cases b
        · exact v.1.2
        · exact v.2
      · exact ih v.1.1 (by omega)
  have f := aux 106 finite hi
  rw [edge,decide_eq_true_eq] at f
  exact f h

def raw (q : Nat) (w : Word) := Pace.pay (Product.read small q w)

theorem unfoldRaw (q : Nat) (b : Bool) (w : Word) :
    raw q (b::w)=Pace.due (unit small q b % 4) ++ raw (unit small q b / 4) w := by
  by_cases e : unit small q b % 4=0 <;> simp [raw,Pace.pay,Product.read,Pace.due,e]

theorem sink (w : Word) : raw 104 w=[] := by
  have both (b : Bool) : unit small 104 b=416 := by cases b <;> rfl'
  induction w with
  | nil => rfl
  | cons b w h =>
    rw [unfoldRaw,both]
    exact h

theorem body (c : Nat) (u : c<4) (v : c≠3) :
    ∃ z : Word, Pace.due c=z.map digit := by
  have t : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases t with rfl|rfl|rfl
  · exact ⟨[],rfl⟩
  · exact ⟨[false],rfl⟩
  · exact ⟨[true],rfl⟩

theorem ends (q : Nat) (lo : 0<q) (hi : q≤106) (w : Word)
    (h : 3 ∈ raw q w) : ∃ z, ∀ u, raw q (w++u)=Character.output z := by
  induction w generalizing q with
  | nil => simp [raw,Pace.pay,Product.read] at h
  | cons b w ih =>
    by_cases v : unit small q b % 4=3
    · refine ⟨[],fun u => ?_⟩
      rw [List.cons_append,unfoldRaw,target q lo hi b v,v,sink]; rfl
    · have r : 3 ∉ Pace.due (unit small q b % 4) := by
        unfold Pace.due
        split <;> simp [Ne.symm v]
      have s := Capacity.inside Capacity.sizes.1 lo hi b
      rw [unfoldRaw,List.mem_append] at h
      obtain ⟨t,a⟩ := ih _ s.1 s.2 (h.resolve_left r)
      obtain ⟨z,e⟩ := body (unit small q b % 4) (Nat.mod_lt _ (by decide)) v
      refine ⟨z++t,fun u => ?_⟩
      rw [List.cons_append,unfoldRaw,e,a]
      simp only [Character.output,List.map_append,List.append_assoc]

theorem ready (w : Word) (h : 3 ∈ raw 1 w) :
    ∃ z, raw 1 w=Character.output z ∧ ∀ u, raw 1 (w++u)=raw 1 w := by
  obtain ⟨z,k⟩ := ends 1 (by decide) (by decide) w h
  have e := k []
  rw [List.append_nil] at e
  exact ⟨z,e,fun u => (k u).trans e.symm⟩

theorem views (w : Word) :
    Observable.run Observable.initial w=Stream.strip 0 (raw 1 w) ∧
    CellStream.run CellStream.initial w=CellStream.feed CellReader.first (raw 1 w) := by
  constructor
  · rw [Observable.online,Main.transduce,Capacity.fixed]; rfl
  · rw [CellStream.composes,raw,CellStream.silent,← Capacity.fixed]; rfl

theorem stable (w : Word) (h : 3 ∈ raw 1 w) (u : Word) :
    Observable.run Observable.initial (w++u)=Observable.run Observable.initial w ∧
    CellStream.run CellStream.initial (w++u)=CellStream.run CellStream.initial w := by
  obtain ⟨_,_,a⟩ := ready w h
  rw [(views (w++u)).1,(views (w++u)).2,(views w).1,(views w).2,a]
  exact ⟨rfl,rfl⟩

theorem unsealed {l : List Nat} (h : 3 ∉ l) : Character.decode l=none := by
  cases v : Character.decode l with
  | none => rfl
  | some z =>
    rw [(Character.checked _ _).mp v,Character.output] at h
    exact (h (by simp)).elim

theorem both (w : Word) :
    CellStream.decode w=(Character.decode (raw 1 w)).map Standard.out ∧
    Observable.decodeBits w=(Character.decode (raw 1 w)).map
      (fun z => Standard.out z ++ CellLag.rest z) := by
  rw [CellStream.decode,Observable.decodeBits,← Observable.online,(views w).1,(views w).2]
  by_cases h : 3 ∈ raw 1 w
  · obtain ⟨z,e,_⟩ := ready w h
    have d (y : Word) : Character.decode (Character.output y)=some y :=
      (Character.checked _ _).mpr rfl
    rw [e,d]
    exact ⟨(Character.checked _ _).mpr (CellStream.committed z),
      (Character.checked _ _).mpr (CellLag.reading z)⟩
  · have g := mt (CellStream.alarm CellReader.first (raw 1 w)).mp h
    have k := mt (Stream.alarm 0 (raw 1 w)).mp h
    rw [unsealed h,unsealed g,unsealed k]
    exact ⟨rfl,rfl⟩

end

#print axioms Fixed50.Finalizer.finite
#print axioms Fixed50.Finalizer.target
#print axioms Fixed50.Finalizer.unfoldRaw
#print axioms Fixed50.Finalizer.sink
#print axioms Fixed50.Finalizer.body
#print axioms Fixed50.Finalizer.ends
#print axioms Fixed50.Finalizer.ready
#print axioms Fixed50.Finalizer.views
#print axioms Fixed50.Finalizer.stable
#print axioms Fixed50.Finalizer.unsealed
#print axioms Fixed50.Finalizer.both
end Fixed50.Finalizer
