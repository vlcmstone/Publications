import F50Grid

/- The same Proposition as Grid.paid1. Divide the certificate into
   separate declarations so reduction caches need not overlap. -/
namespace Fixed50.Parts
open Bare Bare.Tree Relay Physical Boundaries
open _root_.Relay.Grid (All)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def writeCheck (k n : Nat) : Prop :=
  let p := (Fixed50.Grid.entry k).1
  let e := (Fixed50.Grid.entry k).2
  let f := writer p e
  Invoice.render (Invoice.parse f) = f ∧
  Invoice.run n (Invoice.parse f) [] [] = some (addition p e)

def portsCheck (k : Nat) (rates : List Nat) : Prop :=
  All (Fixed50.Grid.laneTest (Fixed50.Grid.entry k).1 (Fixed50.Grid.entry k).2 rates) 5

def readsCheck (k : Nat) (rates : List Nat) : Prop :=
  let p := (Fixed50.Grid.entry k).1
  let e := (Fixed50.Grid.entry k).2
  All (Fixed50.Grid.query e.dest (addition p e) (Fixed50.Grid.writes p e) (rates.drop 5)) 50

theorem join (k n : Nat) (rates : List Nat)
    (w : writeCheck k n) (p : portsCheck k rates) (r : readsCheck k rates) :
    Fixed50.Grid.Paid k :=
  Fixed50.Grid.redeem k n rates ⟨w,p,r⟩

def One.rates : List Nat :=
  [3675,3531,3509,3503,3501,0,3660,3670,3656,1098,1102,1106,1114,1118,1122,1132,1136,1140,1148,1152,1156,1160,1164,1168,1172,1176,1180,1184,1188,1192,1196,1200,1204,1208,1212,1216,1220,1224,1228,1232,1236,1240,1244,1248,1252,1256,1260,1264,1268,0,1276,1280,0,1288,0]

theorem One.write : writeCheck 1 3826 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem One.ports : portsCheck 1 One.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem One.reads : readsCheck 1 One.rates := by
  with_unfolding_all exact
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem One.paid : Fixed50.Grid.Paid 1 := Parts.join 1 3826 One.rates One.write One.ports One.reads

#print axioms Fixed50.Parts.join
#print axioms Fixed50.Parts.One.write
#print axioms Fixed50.Parts.One.ports
#print axioms Fixed50.Parts.One.reads
#print axioms Fixed50.Parts.One.paid
end Fixed50.Parts
