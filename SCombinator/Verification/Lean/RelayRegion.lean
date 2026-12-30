import RelayHeld
import RelayDomain

/- Even a negative reply below a missing action remains negative. Addresses
   excluded from the request can evolve without affecting the chosen ones. -/
namespace Relay.Fibre
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}

open Forest (Stage Side view)
open Look (scan arms spot)
variable {word : Bits}

theorem exactRegion (law : Service.Laws v) (g : Stage v p M u l q c ids x) (h : 8∉ids)
    (f : Path x y) (e : Forest.has (.fork l q) word=true) :
    Look.walk p word c y=view M word l q c := by
  induction word generalizing l q c ids x y with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨a,b,d,t,_,v₀,k,j,p₀,p₁⟩ := reveal law g h f
    have m : Side v p M u (bif i then q else l) c i (bif i then b else a) := by
      cases i;exact k;exact j
    have r : Path (bif i then b else a) (bif i then t else d) := by
      cases i;exact p₀;exact p₁
    rw [Look.walk,v₀,view]
    have f₀ : Forest.has (bif i then q else l) s=true := by cases i <;> exact e
    generalize (bif i then q else l) = z at m f₀ ⊢
    cases z with
    | leaf => contradiction
    | fork l q =>
      rw [Side] at m
      unfold Canopy.Edge at m
      cases z : M i c.q c.a with
      | none =>
        rw [z] at m
        simp only [stopped (p:=p) (c:=c) m r]
      | some a =>
        obtain ⟨a,w,d⟩ := a
        rw [z] at m
        have k := paid law (c:=c) (j:=a) (w:=w) (d:=d) m r
        simp only [k]
        exact ih (l:=l) (q:=q) (c:=Tape.move c a w d) m (Look.packet _ _ _ _) r f₀


theorem zeroTag (x : Tree) : Markers.note (app (app S (Boot.key 0)) x)=none := by
  cases t : Markers.note (app (app S (Boot.key 0)) x) with
  | none => rfl
  | some i =>
    obtain ⟨p,_,h⟩ := Birth.found t
    have d : 0=i := Markers.distinct.mp (app.inj h).1
    subst i
    exact ((by decide : 0∉Compile.marks) p).elim

theorem skipBoot {r : List Tree} (v : Version) (w u : Bits)
    (h : Markers.safe (chain x (Service.extra v w u))) (g : Rel (Service.extra v w u) r)
    (y : Tree) : Look.scan (chain y r) = Look.scan y := by
  let d := Blocks.body v (Compile.store v w) u
  let a := BinaryShell.residue (Compile.controller v) d
  have k : Markers.safe a := h.1.2.1
  cases g with
  | cons e f =>
    have plain := Markers.forever e k (by intro i t;cases t)
    cases f with
    | cons j f =>
      cases f
      obtain ⟨_,_,rfl,u,g⟩ := Shield.pair j
      obtain ⟨_,_,rfl,t,_⟩ := Shield.pair g
      rw [Look.cons,Look.cons,Markers.stiff 0 u,Shield.fixed t]
      simp only [chain,List.foldl_nil]
      rw [Look.scan,zeroTag]
      exact Look.clear _ plain y

theorem after (law : Service.Laws v) (g : Forest.Root v p M u w l q x)
    (h : Markers.safe x) (f : Path x y) (e : Forest.has (.fork l q) word=true) :
    Look.walk p word (Contract.input p w) y=view M word l q (Contract.input p w) := by
  obtain ⟨_,rfl,k⟩ := g
  obtain ⟨_,_,rfl,i,j⟩ := separate (stage law k) f
  have eq := exactRegion law k (by simp) i e
  cases word with
  | nil => rfl
  | cons t s =>
    rw [Look.walk,skipBoot _ _ _ h j]
    rw [Look.walk] at eq
    exact eq

#print axioms Relay.Fibre.exactRegion
#print axioms Relay.Fibre.skipBoot
#print axioms Relay.Fibre.after
end Relay.Fibre
