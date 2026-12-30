import RelayOrdinary

/- A passage links actual S contractions to a consecutive observation
   interval. Entries 1 and 2 pay bits false and true. 3 commits the word.
   Delays are kept until the very last comparison with the physical clock. -/
namespace Relay.Pace
open Bare Growth Contract Envelope
open Witness (bits)
open Language (count cues)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def pay (l : List Nat) := l.filter (fun j => j != 0)
def due (c : Nat) := if c = 0 then [] else [c]
def bill (c t : Nat) := if t = 2 then (if c=2 then [3] else []) else due c

def Span (s t : Nat) (x y : Tree) (a b : Nat) (o : List Nat) (m : Nat) : Prop :=
  ∀ l, ∃ d r os, Trace (chain x l) d (chain y r) ∧ os.length=d.length ∧ m ≤ d.length ∧
    link s a t b (bits d) os ∧ pay os=o ∧ (b=3 → ∃ w, os=w++[3])

variable {s i t a b c m n : Nat} {u v : List Nat} {x y z : Tree}

theorem empty (n : Nat) : pay (List.replicate n 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => unfold pay at *; rw [List.replicate_succ,List.filter_cons]; exact ih

theorem quiet (p : Path s t x y) (h : a ≠ 3) : Span s t x y a a [] 0 := by
  intro l
  obtain ⟨d,r,g,w⟩ := p l
  exact ⟨d,r,_,g,List.length_replicate, Nat.zero_le _,w a h,empty _,fun e => (h e).elim⟩
theorem Span.weaken (p : Span s t x y a b u m) (h : n ≤ m) : Span s t x y a b u n := by
  intro l
  obtain ⟨d,r,o,g,w,f,k,e,j⟩ := p l
  exact ⟨d,r,o,g,w,Nat.le_trans h f,k,e,j⟩
theorem Span.trans (p : Span s i x y a b u m) (q : Span i t y z b c v n) :
    Span s t x z a c (u++v) (m+n) := by
  intro l
  obtain ⟨d,r,o,g,w,f,k,e,j⟩ := p l
  obtain ⟨d',r',o',g',w',f',k',e',j'⟩ := q r
  refine ⟨d++d',r',o++o',Arcs.concat g g' rfl,?_,?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_append,w,w']
  · rw [List.length_append]; exact Nat.add_le_add f f'
  · rw [bits,List.map_append]; exact compose k k'
  · unfold pay at *
    rw [List.filter_append,e,e']
  · intro a
    obtain ⟨t,h⟩ := j' a
    exact ⟨o++t,by rw [h,List.append_assoc]⟩
theorem Span.before (p : Path s i x y) (h : a ≠ 3) (q : Span i t y z a b u n) :
    Span s t x z a b u n := by
  simpa only [Nat.zero_add,List.nil_append] using (quiet p h).trans q
theorem Span.after (p : Span s i x y a b u m) (h : b ≠ 3) (q : Path i t y z) :
    Span s t x z a b u m := by
  simpa only [Nat.add_zero,List.append_nil] using p.trans (quiet q h)

theorem shape (c tag : Nat) (w : List Bool) (n : Nat) :
    cues c tag n w = cues c tag n (List.replicate w.length false) := by
  induction w generalizing n with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,List.replicate_succ,cues,cues,ih]
    have e : (List.replicate w.length false = []) ↔ w=[] := by simp
    simp only [e]

def Exact (c tag : Nat) (w : List Bool) :=
  let os := cues c tag 0 w
  os.length=w.length ∧ pay os=bill c tag ∧
   (count c tag=3 → ∃ w, os=w++[3])
theorem exactCues {tag : Nat} (f : tag=2 ∨ tag=3) (a : c<3)
    {w : List Bool} (k : w.length = (if tag=2 then 66 else 70)) : Exact c tag w := by
  unfold Exact
  rw [shape,k]
  have h : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases f with rfl|rfl <;> rcases h with rfl|rfl|rfl
  all_goals refine ⟨rfl,rfl,?_⟩
  all_goals first | (intro h; contradiction) | exact fun _ => ⟨List.replicate 65 0,rfl⟩

#print axioms Relay.Pace.quiet
#print axioms Relay.Pace.Span.trans
#print axioms Relay.Pace.Span.before
#print axioms Relay.Pace.Span.after
#print axioms Relay.Pace.exactCues
end Relay.Pace
