import RelayFreshPrefix
import RelayRules

/- For the same fixed discarded suffix, every development inside the
   operands has a projected orbit and the new roots remain common. -/
namespace Relay.Fresh
open Bare Bare.Tree Free Contract
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Env} {t u a b f x z : Form} {y d e j : Tree} {i n : Nat} {m l : List Nat}
variable {r s : List Tree} {q : Rule} {w : Watch}

theorem tailEq (h : chain y r=chain y s) : r=s := by
  have g : chain S (args y [])=y := Contract.build y []
  rw [← g,Growth.cat,Growth.cat] at h
  have k := congrArg (fun t => args t []) h
  simp only [argsChain,List.append_nil,args] at k
  exact List.append_cancel_left k

def Event : Watch → Tree → Tree → Prop
 | .call,d,e => Rim d e
 | .note,app f x,app a t => Rim f a ∧ Path x t
 | .split,app f x,app a t => Rim f a ∧ Rim x t
 | _,_,_ => False

theorem see (p : Mirror v t y) (h : checkRoots w t=true) : Event w (erase v t) y := by
  obtain ⟨k,g⟩ := Bool.and_eq_true_iff.mp h
  cases t with
  | atom | hole => contradiction
  | pair m f x =>
    obtain ⟨a,b,rfl,s,z⟩ := p.peel k
    cases w with
    | call => exact p.rim k
    | note => exact ⟨s.rim g,z.path⟩
    | split =>
      obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp g
      exact ⟨s.rim i,z.rim j⟩

def Projects (v : Env) (q : Rule) :=
  ∃ r : List Tree, r.length=q.extra ∧
    orbit (erase v q.input) q.steps=some (chain (erase v q.output) r) ∧
    ∀ x, Rim (erase v q.input) x →
      ∃ j d s, j≤q.steps ∧ orbit x j=some (chain d s) ∧ Rel r s ∧ Event q.watch (erase v q.output) d

theorem project (law : RuleValid q) (c : clean q.input=q.input) (v : Env) : Projects v q := by
  unfold RuleValid report at law
  cases e : play q.steps 1 (mark q.input) with
  | none => rw [e] at law;contradiction
  | some z =>
    obtain ⟨f,l⟩ := z
    rw [e] at law
    cases p : takePrefix q.extra f with
    | none => simp [p] at law
    | some g =>
      change (takePrefix q.extra f).bind (fun t => if checkRoots q.watch t && l.all guarded then
        some (clean t) else none) = some q.output at law
      rw [p,Option.bind_some] at law
      split at law
      · rename_i k
        have eye := (Bool.and_eq_true_iff.mp k).1
        have ok := (Bool.and_eq_true_iff.mp eye).1
        have out := congrArg (erase v) (Option.some.inj law)
        rw [cleanErase] at out
        obtain ⟨r,len,h⟩ := decompose p v
        obtain ⟨width,t⟩ := playSound e v
        have step := t.run.1
        rw [List.length_map,width,markErase,h,out] at step
        refine ⟨r,len,step,fun x d => ?_⟩
        obtain ⟨j,y,s,o,b⟩ := (start c d).project e
        obtain ⟨l,u,w,_,z,h',rfl,g'⟩ := b.extract p ok
        have eq := tailEq (h.symm.trans h')
        subst l
        exact ⟨j,w,u,s,o,z,out ▸ see g' eye⟩
      · contradiction

theorem grid (v : Env) : ∀ q ∈ Table.rules, Projects v q := by
  intro q h
  apply project (Table.all q h)
  simp only [Table.rules,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

#print axioms Relay.Fresh.tailEq
#print axioms Relay.Fresh.see
#print axioms Relay.Fresh.project
#print axioms Relay.Fresh.grid
end Relay.Fresh
