import F50Backwards
import F50Section
import RelayBifurcate

/- Passing to a predecessor is essential. The resulting product need
   not be an immediate factorization of the initially observed reduct. -/
namespace Fixed50.Gate
open Bare Bare.Tree Relay Physical Free
open Relay.Bifurcate (Frame factor pair opened before excluded)
open Relay.Projection (PartOf)
open Fixed50.Backwards (fork forkIn)
open LeftmostH (Step)
open Relay.Fibre (Live)
open Cube (Layout Mask)
open Contract (chain)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def penOf (b : Bool) := writer (.run .fork) (.old (Bifurcate.choice b))
def arm (b : Bool) (x : Tree) := app (penOf b) x
theorem rigid (b : Bool) : Preserve.Rigid (penOf b) := Integrity.write _ _
theorem arity (b : Bool) : LeftmostH.ar (penOf b)=2 := by
  have base (w : Tree) (r : List Tree) (h : LeftmostH.ar w=2) : LeftmostH.ar (Input.op w r)=2 := by
    induction r generalizing w with
    | nil => exact h
    | cons t r ih => exact ih (Input.I w [S,OutputGuard.T,Input.D3 t]) rfl
  exact base Input.A _ rfl

theorem split {E} (e : Frame E) (x : Tree) :
    Step (E (opened 8 (pen fork) x))
      (pair E (arm false x) (arm true x) (Boot.tail 8 x)) :=
  e.step (.left _ (.here _ _ _))

variable {a t : Tree}
theorem physical (w : Word) (p : Path (seed w) t)
    (u : PartOf t a) (n : Markers.note a = some 8) :
    ∃ (E : Tree → Tree) (x y : Tree), Frame E ∧ Function.Injective E ∧
      Path (seed w) (E (before 8 (pen fork) x)) ∧
      Step (E (before 8 (pen fork) x)) (E (opened 8 (pen fork) x)) ∧
      Path (E (opened 8 (pen fork) x)) t ∧
      a=Boot.tail 8 y ∧ Path x y ∧ (∀ q z, ¬Path (ReadoutH.miss q z) x) ∧
      ∀ l r, Path (arm false x) l → Path (arm true x) r →
        Path (E (opened 8 (pen fork) x)) (pair E l r a) := by
  obtain ⟨_,j,_,_,one,b,c,x,y,h,d,z,g,rfl,q⟩ := Integrity.physical w p u n
  obtain rfl : fork=j := one _ forkIn rfl
  obtain ⟨E,e,rfl,rfl⟩ := factor d
  refine ⟨E,x,y,e,e.injective,h,z,g,rfl,q,excluded q n,?_⟩
  intro l r k m
  exact .more (split e x) (e.path ((k.pair m).pair (Path.pair (.nil _) q)))


variable {d e : List Nat} {f g : Mask → Tree} {x y : Tree}
theorem tail (l : Layout d x f) (h : Live x) (r : List Tree) :
    Layout d (chain x r) (fun u => chain (f u) r) := by
  induction r generalizing x f with
  | nil => exact l
  | cons y r ih =>
    have step : Layout d (app x y) (fun u => app (f u) y) := by
      simpa only [List.append_nil] using Layout.join h l (.still y)
    exact ih step (h.ap y)

theorem prepare_frontier {r : List Tree} (p : Path t (chain (app x y) r)) (h : Live x)
    (l : Layout d x f) (k : Layout e y g) :
    Layout (d++e) t (fun u => chain (app (f u) (g u)) r) :=
  .wait p (tail (.join h l k) (h.ap y) r)

theorem gateProduct (x : Tree) (r : List Tree) (h : Live (arm false x))
    (l : Layout d (arm false x) f) (k : Layout e (arm true x) g) :
    Layout (d++e) (chain (opened 8 (pen fork) x) r)
      (fun u => chain (app (f u) (g u)) (Boot.tail 8 x::r)) := by
  have ctx (s : List Tree) : Frame (fun z => chain z s) := by
    have grow {E} (j : Frame E) (u : List Tree) : Frame (fun z => chain (E z) u) := by
      induction u generalizing E with
      | nil => exact j
      | cons a t ih => exact ih (.left a j)
    exact grow .hole s
  exact prepare_frontier (.more (split (ctx r) x) (.nil _)) h l k

theorem firstTerminal {u v : Tree} {r : List Tree} (i : Nat)
    (p : Path u v) (off : ¬Beacon.On v) (s : Step v (chain OutputGuard.J (Beacon.flag::r))) :
    Layout [i] u (fun a => if a i then chain OutputGuard.J (Beacon.flag::r) else v) :=
  .wait p (.last i s (fun h => off (Beacon.remain h)))

#print axioms Fixed50.Gate.rigid
#print axioms Fixed50.Gate.arity
#print axioms Fixed50.Gate.split
#print axioms Fixed50.Gate.physical
#print axioms Fixed50.Gate.tail
#print axioms Fixed50.Gate.prepare_frontier
#print axioms Fixed50.Gate.gateProduct
#print axioms Fixed50.Gate.firstTerminal
end Fixed50.Gate
