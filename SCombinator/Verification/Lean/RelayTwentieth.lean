import RelayRecolour

/- The exterior list belongs to the surrounding context. Only an
   intact subterm of the productive prefix is a valid new start. -/
namespace Relay.Intact
open Bare Bare.Tree Free Contract Fresh Fibre
set_option maxHeartbeats 1550000
set_option maxRecDepth 8192
variable {r a b c d t u y z x f g : Tree} {i j k n : Nat} {s l m q : List Tree}

/- Of the twenty upper steps still outstanding at the exceptional offset,
   either the seventh is paid in the development, or the two roots meet. -/
theorem twenty (v : Live y) (h : Live r) (p : Rel (args a []) (args (chain r s) []))
    (e : orbit a 20=some (chain y l)) (u : Catches a y l 6) :
    Outcome r s y l := by
  obtain ⟨f,o,_⟩ := peel (((h.extra s).up (Cone.rebuildPath p)) 1)
  obtain ⟨b,j,z⟩ := Wide.first h p o
  have act := ((h.extra s).up (Cone.rebuildPath p)).down (.more (headStep o) (.nil _))
  obtain ⟨g,i⟩ := act 5
  obtain ⟨k,d,bnd,a',m⟩ := z.interval i
  have j' : orbit (chain r s) (k+1)=some d := by rw [Free.shift j];exact a'
  have o' : orbit a 6=some g := (Free.shift o 5).trans i
  rcases m.expose with t|⟨q,q',t⟩
  · obtain ⟨_,f,g⟩ := u _ _ o' t
    exact .inl ⟨_,(Free.path j').trans f,g⟩
  · have ag : orbit g 14=some (chain y l) := (addition o' 14).symm.trans e
    have eq : orbit q 13=some (chain y l) := (Free.shift q' 13).symm.trans ag
    obtain ⟨i',_,h',t',w⟩ := t.interval eq
    exact finish h v ((addition j' i').trans t') w (by omega) (by omega)

theorem position (e : orbit x n=some y) (p : Path x b) :
    Path y b ∨ ∃ j a, j<n ∧ orbit x j=some a ∧ Rel (args a []) (args b []) := by
  induction n generalizing x with
  | zero => cases e;exact .inl p
  | succ n ih =>
    rcases Cone.splitPath p with u|⟨t,f,g⟩
    · exact .inr ⟨0,_,by omega,rfl,u⟩
    · rw [Free.shift f] at e
      rcases ih e g with q|⟨j,a,k,o,d⟩
      · exact .inl q
      · exact .inr ⟨j+1,a,by omega,(Free.shift f _).trans o,d⟩

def Bounds (x y : Tree) (l : List Tree) (n : Nat) :=
  ∀ j, j<n → n≤j+19 ∨ Catches x y l j ∨ (n=j+20 ∧ Catches x y l (j+6))

theorem Bounds.window (e : orbit x n=some (chain y l)) (g : Bounds x y l n) :
    Window x y l := by
  intro v r s h p
  rcases position e p with q|⟨j,a,k,o,d⟩
  · exact .inl q
  right
  rcases g j k with t|t|⟨rfl,t⟩
  · have e' : orbit a (n-j-1+1)=some (chain y l) := by
      rw [← addition o, show j+(n-j-1+1)=n by omega]
      exact e
    exact segment h v e' d (by omega)
  · exact .inl (t _ _ o d)
  · exact twenty v h d ((addition o 20).symm.trans e)
      (fun a b i => t a b ((addition o _).trans i))

def Across (x y : Tree) (l : List Tree) :=
  ∀ s, Window (chain x s) y (l++s)

theorem across (e : orbit x n=some (chain y l)) (g : Bounds x y l n) :
    Across x y l := by
  intro q v
  have a := more e q
  rw [Growth.cat] at a
  have h := (v.extra l).up (Free.path e)
  apply Bounds.window a _ v
  intro j hj
  rcases g j hj with t|t|⟨d,t⟩
  · exact .inl t
  · exact .inr (.inl (t.extra h q))
  · exact .inr (.inr ⟨d,t.extra h q⟩)

#print axioms Relay.Intact.twenty
#print axioms Relay.Intact.position
#print axioms Relay.Intact.Bounds.window
#print axioms Relay.Intact.across
end Relay.Intact
