import F50Parts1

/- Five blocks of ten questions are sufficient. Each block keeps the
   original absolute index inside the rate table. In particular there
   is no shift in the row number sent to the physical bank. -/
namespace Fixed50.Parts
open _root_.Relay.Grid (All)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def ask (k : Nat) (rates : List Nat) : Nat → Prop :=
  let p := (Grid.entry k).1
  let e := (Grid.entry k).2
  Grid.query e.dest (Physical.addition p e) (Grid.writes p e) (rates.drop 5)

def ten (P : Nat → Prop) (n : Nat) := All (fun j => P (n+j)) 10

theorem appendTen {P : Nat → Prop} {n : Nat} (a : All P n) (b : ten P n) :
    All P (n+10) := by
  obtain ⟨p9,p8,p7,p6,p5,p4,p3,p2,p1,p0,_⟩ := b
  exact ⟨p9,p8,p7,p6,p5,p4,p3,p2,p1,p0,a⟩

theorem assemble {k : Nat} {rates : List Nat}
    (a : ten (ask k rates) 0) (b : ten (ask k rates) 10)
    (c : ten (ask k rates) 20) (d : ten (ask k rates) 30)
    (e : ten (ask k rates) 40) : readsCheck k rates :=
  appendTen (appendTen (appendTen (appendTen (appendTen True.intro a) b) c) d) e

#print axioms Fixed50.Parts.appendTen
#print axioms Fixed50.Parts.assemble
end Fixed50.Parts
