import RelayReach
import RelayBank

namespace Relay.Ordinary
open Bare Bare.Tree Compile Engine Envelope Transit Reach Input
open Rows (Row State rows enabled allowed update)
open Blocks (Version)
open Bank (History addition Reads Writes)
open _root_.Relay.Ledger (response selected)
open Contract (chain)
open Witness (bits)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {v : Version} {u : State} {i : Row} {z x y q h p : Tree}
  {l r : List Tree} {a rest : List Row}

def Mem (v : Version) (u : State) (z : Tree) :=
  ∃ l, History v u l ∧ Stack .right (Orientation.bottom (controller v)) l z
def body (v : Version) (l : List Row) (z : Tree) := program v l ⊛ t z
theorem init (v : Version) (r w : List Bool) :
    Mem v (Local.initial r w) (plain (controller v)
      (Input.load (data v r w) (Orientation.bottom (controller v)))) :=
  ⟨_,.init r w,(loaded _ _).shift ⟨p7_3_3 _ _,p8_4_4 _ _⟩⟩
theorem renew (m : Mem v u z) (x : Tree) : Mem v u (bridge z x) := by
  obtain ⟨r,h,w⟩ := m
  exact ⟨r,h,w.shift ⟨fun b => p38_3_3 z b x,fun b => p39_4_4 z b x⟩⟩
theorem saved (h q z : Tree) : Pass .right (K h (Y q z)) z := by
  have g : Pass .right (Y q z) z :=
    ⟨fun b => p21_3_3 z b q,fun b => p22_4_4 z b q⟩
  have j : Pass .right (K h (Y q z)) (Y q z) :=
    ⟨fun b => p23_3_3 _ b h,fun b => p24_4_4 _ b h⟩
  exact j.trans g
theorem returned (q z p x : Tree) (b : Bool) :
    Pass .right (ret (Y q z) (response p x b)) z := by
  have g : Pass .right (Y q z) z :=
    ⟨fun b => p21_3_3 z b q,fun b => p22_4_4 z b q⟩
  have j : Pass .right (ret (Y q z) (response p x b)) (Y q z) := by
    cases b
    · exact ⟨fun a => p26_3_3 x _ a,fun a => p27_4_4 x _ a⟩
    · exact ⟨fun a => p29_3_3 x _ a p,fun a => p30_4_4 x _ a p⟩
  exact j.trans g

def marksOK (i : Row) : Bool :=
  if i.tag ∈ marks then i.note.isNone
  else decide (i.edges.length≤1)
theorem marked : rows.all marksOK = true := by decide

theorem small {x y : Tree} {d : List Tree} (g : Trace x d y)
    (j : (9,0,bits d) ∈ Language.offers 6) : Path 6 9 x y := by
  intro l
  refine ⟨_,_,g.suffix l,fun c h => ?_⟩
  have k : link 6 c 9 c (bits d) (Language.cues c 0 0 (bits d)) :=
    arc (s:=6) (9,0,bits d) h (old j)
  rw [Arcs.neutral,show (bits d).length=d.length by simp [bits]] at k
  intro a b f
  exact k f

theorem naked (x : Tree) : Path 6 9 x x := small (.nil _) (by decide)
theorem one (h j x : Tree) : Path 6 9 (S ⊛ h ⊛ j ⊛ x) (h ⊛ x) := by
  intro l
  have k : Path 6 9 (S ⊛ h ⊛ j ⊛ x) (h ⊛ x ⊛ (j ⊛ x)) := by
    refine small (d:=[x]) (.next rfl rfl (.nil _)) ?_
    simp only [bits,List.map_cons,List.map_nil]
    cases Delta.odd x <;> decide
  obtain ⟨d,r,g,w⟩ := k l
  exact ⟨_,(j ⊛ x)::r,g,w⟩
theorem two (h j k x : Tree) :
    Path 6 9 (S ⊛ (S ⊛ h ⊛ j) ⊛ k ⊛ x) (h ⊛ x) := by
  intro l
  have g : Path 6 9 (S ⊛ (S ⊛ h ⊛ j) ⊛ k ⊛ x) (h ⊛ x ⊛ (j ⊛ x) ⊛ (k ⊛ x)) := by
    refine small (d:=[x,x]) (.next rfl rfl (.next rfl rfl (.nil _))) ?_
    simp only [bits,List.map_cons,List.map_nil]
    cases Delta.odd x <;> decide
  obtain ⟨d,r,b,w⟩ := g l
  exact ⟨_,(j ⊛ x)::(k ⊛ x)::r,b,w⟩

theorem stampPath (v : Version) (i : Row) (m : i ∈ rows) (x : Tree) :
    Path 6 9 (stamp i (pen v i) ⊛ x) (selected v i ⊛ x) := by
  have g := List.all_eq_true.mp marked i m
  by_cases k : i.tag ∈ marks
  · simp only [marksOK,k,ite_true] at g
    have u : i.note = none := by
      cases h : i.note with
      | none => rfl
      | some x => rw [h] at g; contradiction
    simp only [stamp,pen,selected,k,ite_true,u]
    cases i.edges with
    | nil => exact one _ _ _
    | cons j r =>
      cases r with
      | nil => exact one _ _ _
      | cons f t => exact two _ _ _ _
  · simp only [marksOK,k,ite_false,decide_eq_true_eq] at g
    have u : pen v i = selected v i := by
      unfold pen selected
      cases h : i.edges with
      | nil => rfl
      | cons a r =>
        cases r with
        | nil => rfl
        | cons b r => simp [h] at g
    rw [u]
    cases e : i.note <;> simp only [stamp,k,ite_false,e]
    · exact naked _
    · exact one _ _ _

theorem dispatch (h y x p : Tree) (b : Bool) :
    Path (target b) 6 (K h y ⊛ response p x b) (h ⊛ ret y (response p x b)) := by
  cases b
  · exact p33_2_6 y x h
  · exact p34_5_6 y x p h

theorem trial (query : Reads v) (edit : Writes v) (d : rows = a ++ i::rest)
    (hist : History v u r) (old : Stack .right (Orientation.bottom (controller v)) r z)
    (ord : i.probe = 0) :
    ∃ x y, Stack .right (Orientation.bottom (controller v)) (addition v i ++ r) y ∧
      Path 7 2 (body v (i::rest) z)
        (ret (Y (program v rest) z) (response (controller v) x (enabled i u)) ⊛ t y) := by
  let h := stamp i (pen v i)
  let q := program v rest
  let k := K h (Y q z)
  have m : i ∈ rows := by rw [d]; simp
  obtain ⟨_,c⟩ := query hist d ord
  obtain ⟨x,_,read⟩ := physical c (.nil (.refl _ k)) (old.shift (saved h q z))
  have start := (p31_7_8 z q h (question i (address rest))).trans read.1
  have mid := (start.trans (dispatch h (Y q z) x (controller v) (enabled i u))).trans
    (stampPath v i m _)
  have w := Machine.frame (edit i m) r
  let carr := ret (Y q z) (response (controller v) x (enabled i u))
  obtain ⟨y,f,write⟩ := physical w (.nil (.refl _ carr))
    (old.shift (returned q z (controller v) x (enabled i u)))
  exact ⟨x,y,f rfl,mid.trans write.2⟩

theorem miss (query : Reads v) (edit : Writes v) (d : rows = a ++ i::rest)
    (mem : Mem v u z) (ord : i.probe = 0) (f : enabled i u = false) :
    ∃ z', Mem v u z' ∧ Path 7 7 (body v (i::rest) z) (body v rest z') := by
  obtain ⟨r,h,g⟩ := mem
  obtain ⟨x,y,_,path⟩ := trial query edit d h g ord
  rw [f] at path
  exact ⟨_,renew ⟨r,h,g⟩ y,(path.trans (p25_2_2 x _ y)).trans (p35_2_7 z y _)⟩

theorem hit (query : Reads v) (edit : Writes v) (d : rows = a ++ i::rest)
    (mem : Mem v u z) (f : enabled i u = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e u = true) :
    ∃ z', Mem v (update i e u) z' ∧ Path 7 7 (body v (i::rest) z) (body v rows z') := by
  obtain ⟨r,h,g⟩ := mem
  obtain ⟨x,y,s,path⟩ := trial query edit d h g (Rows.guard f).2.1
  rw [f] at path
  have m : i ∈ rows := by rw [d]; simp
  exact ⟨y,⟨_,.write h m f edge ok,s⟩,path.trans (p28_2_7 x _ y _)⟩

#print axioms Relay.Ordinary.init
#print axioms Relay.Ordinary.renew
#print axioms Relay.Ordinary.marked
#print axioms Relay.Ordinary.stampPath
#print axioms Relay.Ordinary.trial
#print axioms Relay.Ordinary.miss
#print axioms Relay.Ordinary.hit
end Relay.Ordinary
