import RelayWitness
import RelayRules

/- No assumptions on holes, program, alphabet or surrounding stack.
   The omitted arguments are returned, never silently discarded. -/
namespace Relay.Arcs
open Bare Growth Language Witness Contract
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def odd (v : Slot → Bool) : Form → Bool
  | .atom => true
  | .hole i => v i
  | .pair _ x y => xor (odd v x) (odd v y)
def par (v : Env) (i : Slot) := Delta.odd (v i)
theorem exactBit (v : Env) (x : Form) :
    Delta.odd (erase v x) = odd (par v) x := by
  induction x with
  | atom => rfl
  | hole => rfl
  | pair m a b ha hb =>
    rw [odd,← ha,← hb,erase]
    have addBit (m n : Nat) : Delta.bit (m+n) = xor (Delta.bit m) (Delta.bit n) := by
      have aa : m%2=0 ∨ m%2=1 := by omega
      have bb : n%2=0 ∨ n%2=1 := by omega
      unfold Delta.bit
      rw [Nat.add_mod]
      rcases aa with a0|a1 <;> rcases bb with b0|b1 <;> simp only [*] <;> rfl
    exact addBit _ _

def encoding (r : Rule) (v : Slot → Bool) : List Bool :=
  match play r.steps 1 (mark r.input) with
  | some (_,w) => w.map (fun x => !odd v x)
  | none => []

theorem execution {r : Rule} (ok : RuleValid r) (v : Env) (l : List Tree) :
    ∃ d l', Trace (chain (erase v r.input) l) d (chain (erase v r.output) l') ∧
      d.length = r.steps ∧ bits d = encoding r (par v) := by
  obtain ⟨w,_,f,z,e,_,_,len,_,tr,_⟩ := openRule ok v l
  refine ⟨_,_,tr,by rw [List.length_map,len],?_⟩
  simp only [encoding,e,bits,List.map_map,Function.comp_def,exactBit]

def Path (s t : Nat) (x y : Tree) : Prop :=
  ∀ l, ∃ d l', Trace (chain x l) d (chain y l') ∧
    ∀ c, c ≠ 3 → link s c t c (bits d) (List.replicate d.length 0)

variable {s i t : Nat} {x y z : Tree}

theorem concat {a b d} (h : Trace x a y) (j : Trace y b z) (e : d = a++b) : Trace x d z := by
  subst d
  induction h with
  | nil => exact j
  | next u v _ ih => exact .next u v (ih j)
theorem Path.trans (h : Path s i x y) (j : Path i t y z) : Path s t x z := by
  intro l
  obtain ⟨d,r,a,b⟩ := h l
  obtain ⟨f,w,g,k⟩ := j r
  refine ⟨_,_,concat a g rfl,fun c n => ?_⟩
  rw [bits,List.map_append,List.length_append,← List.replicate_append_replicate]
  exact compose (b c n) (k c n)
theorem Path.refl (s : Nat) (x : Tree) : Path s s x x :=
  fun l => ⟨[],l,.nil _,fun _ _ {_ _} h => h⟩

theorem neutral (c n : Nat) (b : List Bool) :
    cues c 0 n b = List.replicate b.length 0 := by
  induction b generalizing n with
  | nil => rfl
  | cons a b ih =>
    rw [cues,List.length_cons,List.replicate_succ,ih]
    rfl
theorem sound {r : Rule} (ok : RuleValid r)
    (test : ∀ v, (t,0,encoding r v) ∈ offers s) (v : Env) :
    Path s t (erase v r.input) (erase v r.output) := by
  intro l
  obtain ⟨d,w,g,_,e⟩ := execution ok v l
  refine ⟨_,_,g,fun c h => ?_⟩
  have k : link s c t c (bits d) (cues c 0 0 (bits d)) := arc (s:=s) (t,0,bits d) h (by rw [e]; exact test _)
  rw [neutral,show (bits d).length=d.length by simp [bits]] at k
  intro u z j
  exact k j

def valuation (x y z p q h Q k : Bool) : Slot → Bool
  | .x => x
  | .y => y
  | .z => z
  | .p => p
  | .q => q
  | .h => h
  | .Q => Q
  | .k => k

def Covered (s t n : Nat) (r : Rule) : Prop :=
  ∀ x y z p q h Q k : Bool, decide
    ((t,n,encoding r (valuation x y z p q h Q k)) ∈ offers s) = true

theorem Covered.edge {s t n : Nat} {r : Rule} (a : Covered s t n r) (v : Slot → Bool) :
    (t,n,encoding r v) ∈ offers s := by
  have g := of_decide_eq_true (a (v .x) (v .y) (v .z) (v .p) (v .q) (v .h) (v .Q) (v .k))
  have eq : valuation (v .x) (v .y) (v .z) (v .p) (v .q) (v .h) (v .Q) (v .k) = v := by
    funext j
    cases j <;> rfl
  rw [eq] at g
  exact g
theorem Covered.path {s t : Nat} {r : Rule} (a : Covered s t 0 r) (ok : RuleValid r) (v : Env) :
    Path s t (erase v r.input) (erase v r.output) := sound ok a.edge v

#print axioms Relay.Arcs.Covered.edge
#print axioms Relay.Arcs.Covered.path
#print axioms Relay.Arcs.exactBit
#print axioms Relay.Arcs.execution
#print axioms Relay.Arcs.concat
#print axioms Relay.Arcs.Path.trans
#print axioms Relay.Arcs.Path.refl
#print axioms Relay.Arcs.neutral
#print axioms Relay.Arcs.sound
end Relay.Arcs
