import RelayTaggedStrip

/- The same 44 certified open-rule bounds imply a genuine, tagged
   restart. Keep the exceptional twentieth step distinct. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term Fresh Fibre
open Intact (Proper more addition Common Catches Bounds position)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {r a b c d t u y z x f g : Tree} {i j k n : Nat} {s l m q : List Tree}

def Outcome (r : Tree) (s : List Tree) (y : Tree) (l : List Tree) :=
  Common (chain r s) y l ∨ Restart r

def Window (x y : Tree) (l : List Tree) :=
  Live y → ∀ r s, Live r → Path x (chain r s) →
    Path (chain y l) (chain r s) ∨ Outcome r s y l

theorem finish (v : Live y) (e : orbit (chain r s) i=some b)
    (u : Wide r (chain y l) b k) (p : 0<k) (q : k≤19) :
    Outcome r s y l := by
  cases y with
  | S => have g := v.wide;cases g
  | app f x =>
    rcases u.strip v with g|⟨w,j,a,d⟩
    · exact .inl ⟨_,Free.path e,g⟩
    · exact .inr ⟨_,_,p,q,j,a,d⟩

theorem segment (h : Live r) (v : Live y) (e : orbit a (n+1)=some (chain y l))
    (p : Rel (args a []) (args (chain r s) [])) (q : n+1≤19) :
    Outcome r s y l := by
  have up := ((h.extra s).up (Cone.rebuildPath p))
  obtain ⟨t,h',_⟩ := peel (up 1)
  obtain ⟨b,j,z⟩ := Wide.first h p h'
  rw [Free.shift h'] at e
  obtain ⟨i,d,k,f,g⟩ := z.interval e
  exact finish (i:=i+1) v (by rw [Free.shift j];exact f) g (by omega) (by omega)

theorem short (e : orbit x n=some (chain y l)) (q : n≤19) : Window x y l := by
  intro v r s h p
  induction n generalizing x with
  | zero => cases e; exact .inl p
  | succ n ih =>
    rcases Cone.splitPath p with u|⟨_,f,g⟩
    · exact .inr (segment h v e u q)
    · rw [Free.shift f] at e
      exact ih e (by omega) g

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
    exact finish v ((addition j' i').trans t') w (by omega) (by omega)

theorem getWindow (e : orbit x n=some (chain y l)) (g : Bounds x y l n) :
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
  apply getWindow a _ v
  intro j hj
  rcases g j hj with t|t|⟨d,t⟩
  · exact .inl t
  · exact .inr (.inl (t.extra h q))
  · exact .inr (.inr ⟨d,t.extra h q⟩)

#print axioms Relay.Tagged.finish
#print axioms Relay.Tagged.segment
#print axioms Relay.Tagged.short
#print axioms Relay.Tagged.twenty
#print axioms Relay.Tagged.getWindow
#print axioms Relay.Tagged.across
end Relay.Tagged
