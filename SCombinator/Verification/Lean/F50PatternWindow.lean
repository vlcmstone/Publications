import F50PulseReader

/- Two independent readings of the same Walk witness, so that replay of
   the window does not also perform the finite checks of the older reader. -/
namespace Fixed50.WindowProof
open Relay.Envelope (Walk)
open Fixed50.PulseBank (initial)
open Fixed50.PulseReader (raw take compose follows)
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

def Gives (r : List Bool → List Nat) :=
  ∀ {w o}, Walk 0 0 w o → ∀ i, r (w.take i)=o.take i

def Compared := ∀ {w o}, Walk 0 0 w o → ∀ i,
  raw (w.take i)=Relay.Product.read Relay.Product.small 1 (w.take i)

theorem window : Gives raw := by
  intro w o a i
  have full : raw w=o := by
    rw [raw,compose]
    exact follows a (by decide) (by decide) (initial _) (initial _)
  have e : raw (w.take i)=(raw w).take i := take w _ _ _ i
  exact e.trans (congrArg (List.take i) full)

theorem viaOutputs (x : Gives raw) (y : Gives (Relay.Product.read Relay.Product.small 1)) :
    Compared := by
  intro w o a i
  exact (x a i).trans (y a i).symm

#print axioms Fixed50.WindowProof.window
#print axioms Fixed50.WindowProof.viaOutputs
end Fixed50.WindowProof
