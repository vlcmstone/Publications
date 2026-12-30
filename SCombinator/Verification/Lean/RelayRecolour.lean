import RelayNineteen

/- The exterior list belongs to the surrounding context. Only an
   intact subterm of the productive prefix is a valid new start. -/
namespace Relay.Intact
open Bare Bare.Tree Free Contract Fresh Fibre
set_option maxHeartbeats 1550000
set_option maxRecDepth 8192
variable {r a b c d t u y z x f g : Tree} {i j k n : Nat} {s l m q : List Tree}

def column : Form → Form
 | .pair _ a b => .pair [0] (column a) (clean b)
 | u => u

theorem clearTwice (a : Form) : clean (clean a) = clean a := by
  induction a <;> simp_all [clean]

theorem columnErase (v : Env) (t : Form) : erase v (column t)=erase v t := by
  induction t <;> simp_all [column,erase,cleanErase]

theorem startColumn {v : Env} {t : Form}
    (p : Rel (args (erase v t) []) (args b [])) : Mirror v (column t) b := by
  induction t generalizing b with
  | atom => exact .zone rfl (Cone.rebuildPath p)
  | hole => exact .zone rfl (Cone.rebuildPath p)
  | pair m f x ih _ =>
    obtain ⟨c,l,rfl,j,k⟩ := SignalPath.split (x:=erase v f) (l:=[erase v x]) p
    cases k with
    | cons h j' =>
      cases j'
      exact .link _ (ih j) (.zone (clearTwice x) (by rw [cleanErase];exact h))

def lineage (rule : Rule) (j : Nat) : Option Form :=
  (play j 1 (mark rule.input)).bind fun p =>
  (play (rule.steps-j) 1 (column p.1)).bind fun q =>
  (takePrefix rule.extra q.1).bind fun g => if alive g then some (clean g) else none

def Catches (x y : Tree) (l : List Tree) (j : Nat) :=
  ∀ a b, orbit x j=some a → Rel (args a []) (args b []) → Common b y l

theorem coloured {rule : Rule} {v : Env} (p : lineage rule j=some rule.output)
    (i : j≤rule.steps) (e : orbit (erase v rule.input) rule.steps=some (chain (erase v rule.output) l)) :
    Catches (erase v rule.input) (erase v rule.output) l j := by
  intro a b h k
  unfold lineage at p
  cases u : play j 1 (mark rule.input) with
  | none => rw [u] at p;contradiction
  | some z =>
    obtain ⟨f,w⟩ := z
    obtain ⟨d,o⟩ := playSound u v
    have e₁ := o.run.1
    rw [List.length_map,d,markErase] at e₁
    rw [e₁] at h;cases h
    rw [u,Option.bind_some] at p
    cases t : play (rule.steps-j) 1 (column f) with
    | none => rw [t] at p;contradiction
    | some u' =>
      obtain ⟨g,w'⟩ := u'
      rw [t,Option.bind_some] at p
      cases z : takePrefix rule.extra g with
      | none => rw [z] at p;contradiction
      | some r =>
        rw [z,Option.bind_some] at p
        split at p
        · rename_i alive'
          have eq := congrArg (erase v) (Option.some.inj p)
          rw [cleanErase] at eq
          obtain ⟨_,_,_,d',m⟩ := (startColumn k).project t
          obtain ⟨l',s,y,_,rs,eg,rfl,g'⟩ := m.extract z alive'
          obtain ⟨len,tr⟩ := playSound t v
          have j' := tr.run.1
          rw [List.length_map,len,columnErase,eg,eq] at j'
          have ex := addition e₁ (rule.steps-j)
          rw [Nat.add_sub_of_le i,e,j'] at ex
          have sameList := tailEq (Option.some.inj ex)
          subst l'
          exact ⟨_,Free.path d',y,s,rfl,eq ▸ g'.rim alive',rs⟩
        · contradiction

theorem Catches.extra (p : Catches x y l j) (v : Live x) (s : List Tree) :
    Catches (chain x s) y (l++s) j := by
  intro a b h k
  obtain ⟨t,t'⟩ := v j
  rw [more t' s] at h
  cases h
  obtain ⟨_,u,rfl,d,m⟩ := SignalPath.split k
  obtain ⟨_,g,z,q,rfl,w,o⟩ := p _ _ t' d
  exact ⟨_,Free.under g (same u),z,q++u,Growth.cat _ _ _,w,concat o m⟩

#print axioms Relay.Intact.startColumn
#print axioms Relay.Intact.coloured
#print axioms Relay.Intact.Catches.extra
end Relay.Intact
