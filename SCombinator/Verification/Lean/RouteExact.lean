import RouteLines
namespace RouteExact
open Head45 Routes60 Dir Indexed DoubleLog RestoreLog
open PowerWord BinaryPacket RouteParts RouteWriter RouteCompile RouteLines SizeH
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
def digits : Nat → Nat → Nat
 | 0,_ => 0
 | _+1,0 => 0
 | k+1,n+1 => 1+digits k (n/2)+(n%2 == 1).toNat
theorem massA (n : Nat) (p : n < 256) : SizeH.cost (mass A n) = 18*digits 8 n := by
  rw [BinaryCount.expansion _ 8 _ p]
  suffices ∀ k n, SizeH.cost (BinaryCount.fast A k n) = 18*digits k n from this _ _
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n; cases n with
    | zero => rfl
    | succ n =>
      cases h : n%2 == 1 <;> simp [BinaryCount.fast,PowerWord.digit,digits,SizeH.cost,h,ih] <;> omega
theorem massB (n : Nat) (p : n < 256) : SizeH.cost (mass B n) = 24*digits 8 n := by
  rw [BinaryCount.expansion _ 8 _ p]
  suffices ∀ k n, SizeH.cost (BinaryCount.fast B k n) = 24*digits k n from this _ _
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih =>
    intro n; cases n with
    | zero => rfl
    | succ n =>
      cases h : n%2 == 1 <;> simp [BinaryCount.fast,PowerWord.digit,digits,SizeH.cost,h,ih] <;> omega

def emitPrice : List Stride.Digit → Nat
 | [] => 0
 | j::ds => 270+48*j.val+emitPrice ds
theorem cellCost (j : Stride.Digit) : SizeH.cost (inner j) = 270+48*j.val := by
  simp [inner,BinaryPacket.tile,spec,BinaryPacket.payload,give,SizeH.cost]
  omega
theorem priceLayers (ds : List Stride.Digit) : SizeH.cost (layer ds) = emitPrice ds := by
  induction ds with
  | nil => rfl
  | cons j ds ih =>
    change SizeH.cost (inner j ++ layer ds) = _
    rw [SizeH.cat,cellCost,ih,emitPrice]

def small (t : Part) := t.gap < 256 ∧ t.h+1+3*t.ds.length+1 < 256
instance (t : Part) : Decidable (small t) := by unfold small; infer_instance

def piecePrice (t : Part) (ts : List Part) :=
  let n := 1+3*t.ds.length
  let e := out t ts
  60+24*(digits 8 (t.h+n+1)+(t.delay+1)+n) +
    (6+18*(1+4*t.ds.length)+emitPrice t.ds) +
    18*(1+digits 8 e+(t.h-e)) + 18*(t.delay+1+(t.k-n))

theorem pieceExact (t : Part) (ts : List Part) (p : small t) :
    SizeH.cost (piece t ts) = piecePrice t ts := by
  have a := (RouteWriter.next t ts).2
  unfold small at p
  have b := massB (t.h+(1+3*t.ds.length)+1) (by omega)
  have f := massA (out t ts) (by omega)
  simp [piece,BinaryPacket.tile,RouteParts.tail,spec,BinaryPacket.payload,
    SizeH.cost,emission,b,f,priceLayers,piecePrice]
  omega
def spacePrice (t : Part) (c : Nat) := 18*(t.gap-carry t c+digits 8 (carry t c))
theorem spaceExact (t : Part) (c : Nat) (p : small t) :
    SizeH.cost (space t c) = spacePrice t c := by
  have a : carry t c ≤ t.gap-1 := Nat.min_le_left _ _
  unfold small at p
  rw [space,spacePrice]
  split
  · rename_i h; rw [h,show carry t c=0 by omega]; rfl
  · have f := massA (carry t c) (by omega)
    simp [RouteParts.tail,SizeH.cost,f]
    omega
def rowPrice : Nat → List Part → Nat
 | _,[] => 0
 | c,t::ts => spacePrice t c + (piecePrice t ts + rowPrice (out t ts) ts)
theorem priceRows (ts : List Part) (c : Nat) (p : ∀ t ∈ ts, small t) :
    SizeH.cost (RouteWriter.rows c ts) = rowPrice c ts := by
  induction ts generalizing c with
  | nil => rfl
  | cons t ts ih =>
    rw [rowPrice,RouteWriter.rows,SizeH.cat,SizeH.cat,pieceExact t _ (p t (by simp)),
        spaceExact _ _ (p t (by simp)),ih _ (fun a h => p _ (by simp [h]))]

def ok (j : Line) := j.index < 50 ∧ RouteWriter.front 0 j.parts < 256 ∧ ∀ t ∈ j.parts, small t
instance (j : Line) : Decidable (ok j) := by unfold ok; infer_instance
def fee (j : Line) :=
  let pen := 6+18*digits 8 (RouteWriter.front 0 j.parts)+18*pad j.parts+rowPrice 0 j.parts
  let query := 12+24*digits 8 (3*j.index+2)+24*(if j.stack then 5 else 3)
  2*(query+pen+21)+BeaconCost.cost j.bit
theorem exactFee (j : Line) (g : ok j) : charge j = fee j := by
  obtain ⟨p,h,k⟩ := g
  have q := massB (3*j.index+2) (by omega)
  have t := priceRows j.parts 0 k
  cases b : j.stack <;>
    simp [RouteLines.charge,RouteCompile.lower,b,RouteWriter.body,fee,SizeH.cost,BinaryStack.probe,q,massA _ h,t] <;> omega
def bill : List Line → Nat
 | [] => 31
 | j::s => fee j+bill s
theorem totalPrice (s : List Line) (p : ∀ j ∈ s, ok j) : RouteLines.total s = bill s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [RouteLines.total,bill,exactFee j (p j (by simp)),ih (fun a m => p a (by simp [m]))]

theorem census : (∀ j ∈ listing, ok j) ∧ bill listing = 1583225 := by decide
theorem controlSize : nodes ctrl = 1583225 := by
  have g : WordMachine.Agree (WordMachine.env program) program := fun _ _ => rfl
  exact (card (s:=listing) g).trans ((totalPrice _ census.1).trans census.2)
theorem route (w : List Bool) : nodes (RouteLines.seed w) = 3197733 + 15168*w.length :=
  RouteCount.exactSize _ _ controlSize
#print axioms census
#print axioms controlSize
#print axioms route
end RouteExact
