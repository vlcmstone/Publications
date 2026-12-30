import F50TurnCost
import F50LoadingCost

/- A lower bound in physical H/LO contractions. The summand extra 50
   keeps the entire restore scan symbolic. No search for the signal. -/
namespace Fixed50.Surcharge
open Bare Bare.Tree Relay Physical
open Fixed50.Price (amount depth wrapped bodyTags Journey)
open Fixed50.TurnCost (extra waste overhead)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def ones : Word → Nat
  | [] => 0
  | b::u => (bif b then 1 else 0)+ones u

theorem floor (t : List Line) : 49*t.length ≤ waste t := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    simp only [waste,List.map_cons,List.sum_cons,List.length_cons,Potential.miss] at ih ⊢
    omega

theorem stop : 2450 ≤ waste rows := by
  have g := floor rows
  rw [inventory.1] at g
  exact g

theorem separator : extra 64 = 2420 := by rfl'
theorem load0 : extra 66 = 4329 := by rfl'
theorem load1 : extra 67 = 6238 := by rfl'
theorem back0 : extra 51 = 8603 := by rfl'
theorem back1 : extra 52 = 10968 := by rfl'

theorem restore :
    extra 50 = waste (rows.take 40) + 1291 ∧ 3251 ≤ extra 50 := by
  have d : rows = rows.take 40 ++ Fixed50.Grid.row 40 :: rows.drop 41 := by rfl'
  have k := TurnCost.found d
  have m : Fixed50.Grid.row 40 ∈ rows := by rw [d];simp
  have e : (Fixed50.Grid.row 40).tag = 50 := by rfl'
  have l := Price.layer m
  rw [e,Price.sizes.2.1] at l
  rw [e,Potential.extra,← l] at k
  have g := floor (rows.take 40)
  rw [List.length_take,inventory.1] at g
  have f : 1960 ≤ waste (rows.take 40) := g
  exact ⟨k,by omega⟩

theorem bit (b : Bool) :
    extra (takeId b) + extra (giveId b) = 12932 + 4274*(bif b then 1 else 0) := by
  cases b
  · rw [show takeId false=66 from rfl,show giveId false=51 from rfl,load0,back0]
    decide
  · rw [show takeId true=67 from rfl,show giveId true=52 from rfl,load1,back1]
    decide

theorem body (p : Word) :
    overhead (bodyTags p) = 2420 + 12932*p.length + 4274*ones p := by
  induction p with
  | nil => simpa [bodyTags,overhead,ones] using separator
  | cons b p ih =>
    have g := bit b
    rw [Price.tags]
    unfold overhead at ih ⊢
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,ones]
    omega

theorem formula (p : Word) :
    overhead (preamble p) = 2420 + 12932*p.length + 4274*ones p + extra 50 := by
  have g := body p
  have e : preamble p = bodyTags p ++ [50] := by simp [preamble,bodyTags,List.append_assoc]
  rw [e]
  unfold overhead at g ⊢
  rw [List.map_append,List.sum_append,g]
  simp

theorem actualPrefix {p z : Word} {js : List Nat} {s : Config}
    (j : Journey (start p z) js s) :
    ∃ k y r, 13 + amount (depth (channel p z)) js + overhead js ≤ k ∧
      Beacon.Trace k (seed (channel p z)) (wrapped (channel p z) y) ∧
      Protocol.At rows s r y := by
  obtain ⟨_,a,t⟩ := Protocol.startAt p z
  obtain ⟨m,y,r,b,e,u⟩ := TurnCost.duration j t
  rw [Price.initialMass] at b
  have ar := Protocol.active u
  have f := BinaryShell.liftTrace controller (Safety.body (channel p z)) (a.comp e) ar
  have ar' : 3 ≤ LeftmostH.ar (app y (BinaryShell.residue controller (Safety.body (channel p z)))) :=
    Nat.le_trans ar (Nat.le_succ _)
  exact ⟨1+(2+(10+m)),y,r,by omega,Boot.liftTrace f ar',u⟩

theorem earliest {p z : Word} {js : List Nat} {s : Config} {i : Nat} {x : Tree}
    (j : Journey (start p z) js s)
    (e : orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x)
    (h : Beacon.On x) :
    13 + amount (depth (channel p z)) js + overhead js ≤ i := by
  obtain ⟨n,y,_,b,t,_⟩ := actualPrefix j
  have v := e.elim (Beacon.pull _ _ h).mp id
  exact Nat.le_trans b (Nat.le_of_not_gt (fun k => t.before k v h))

theorem loading {p z : Word} {i : Nat} {x : Tree}
    (e : orbit (seed (channel p z)) i=some x ∨ LeftmostH.iter (seed (channel p z)) i=some x)
    (h : Beacon.On x) :
    13 + (p.length+1)*(27016+10332*p.length+560*z.length) +
      (2420 + 12932*p.length + 4274*ones p + extra 50) ≤ i := by
  have d := earliest (Price.quiet (Fixed50.loading p z).1) e h
  rw [Price.formula,formula] at d
  exact d

#print axioms Fixed50.Surcharge.floor
#print axioms Fixed50.Surcharge.stop
#print axioms Fixed50.Surcharge.separator
#print axioms Fixed50.Surcharge.load0
#print axioms Fixed50.Surcharge.load1
#print axioms Fixed50.Surcharge.back0
#print axioms Fixed50.Surcharge.back1
#print axioms Fixed50.Surcharge.restore
#print axioms Fixed50.Surcharge.bit
#print axioms Fixed50.Surcharge.body
#print axioms Fixed50.Surcharge.formula
#print axioms Fixed50.Surcharge.actualPrefix
#print axioms Fixed50.Surcharge.earliest
#print axioms Fixed50.Surcharge.loading
end Fixed50.Surcharge
