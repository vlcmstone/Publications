import RelayHeader

/- No bound on either the ROM or the input.  The shared chain has two
   different empty tests.  All five fetches return the leading A. -/
namespace Relay.Bootstrap
open Bare Bare.Tree Input Packets Rows Access Header
open Blocks (Version)
open Bottom (shared image programTail tape)
open Digits (skipBoth)
open Hold (reach whole)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable (v : Version) (r w : List Bool)

def start := lanes r.length ++ [A] ++ shared v r w

theorem y : Fetch (start v r w) (toLane 0) (shared v r w) := by
  have g := reach 8 (content:=shared v r w)
    (skipBoth (Hold.pass (25+5*r.length)) (skipBoth (Hold.pass 5) (skipBoth (Hold.pass 3) (Hold.pass 10))))
  simp only [start,lanes,List.append_assoc,List.singleton_append] at g ⊢
  exact g

theorem right : Fetch (start v r w) (toLane 1) (tape v w) := by
  have s := skipBoth (skipBoth (Hold.pass 5) (skipBoth (Hold.pass 3) (Hold.pass 10)))
    (Bottom.skipToTape v r)
  have f : 2+(2+2)+(18+5*r.length) = 24+5*r.length := by omega
  rw [f] at s
  have g := before (Hold.pass 9) (reach (24+5*r.length) (content:=tape v w) s)
  rw [show 24+5*r.length+1 = 25+5*r.length by omega] at g
  simp only [start,lanes,shared,image,programTail,List.append_assoc,List.singleton_append] at g ⊢
  exact g

theorem left : Fetch (start v r w) (toLane 2) (shared v r w) := by
  have g := before (Hold.pass 9) (before (Hold.pass (25+5*r.length))
    (reach 4 (content:=shared v r w) (skipBoth (Hold.pass 3) (Hold.pass 10))))
  simp only [start,lanes,List.append_assoc,List.singleton_append] at g ⊢
  exact g

theorem state : Fetch (start v r w) (toLane 3) (shared v r w) := by
  have g := before (Hold.pass 9) (before (Hold.pass (25+5*r.length)) (before (Hold.pass 5)
    (reach 2 (content:=shared v r w) (Hold.pass 10))))
  simp only [start,lanes,List.append_assoc,List.singleton_append] at g ⊢
  exact g

theorem rom : Fetch (start v r w) (toLane 4) (image v r w) := by
  have g := before (Hold.pass 9) (before (Hold.pass (25+5*r.length)) (before (Hold.pass 5) (before (Hold.pass 3)
    (reach 9 (content:=image v r w) Bottom.skipInternal))))
  simp only [start,lanes,shared,List.append_assoc,List.singleton_append] at g ⊢
  exact g

theorem ports : ∀ j, j < 5 →
    Port v (start v r w) (toLane j) j (slot (Local.initial r w) j) := by
  obtain ⟨rear,program,inner⟩ := Bottom.initial v r w
  intro j u
  match j with
  | 0 => exact ⟨_,inner,y v r w⟩
  | 1 => exact ⟨_,rear,right v r w⟩
  | 2 => exact ⟨_,inner,left v r w⟩
  | 3 => exact ⟨_,inner,state v r w⟩
  | 4 => exact ⟨_,program,rom v r w⟩
  | k+5 => omega

theorem init (h : Layers.Questions .scan headPart toLane) : Layers.Initial v := by
  intro r w
  have f : Compile.data v r w = headPart ++ start v r w := by
    rw [Bottom.shape,form,start]
    simp only [List.append_assoc]
  have k := ports v r w
  rw [f]
  exact ⟨fun j u => forward (k j u) (link j u),Layers.verify (s:=Local.initial r w) h k⟩

#print axioms Relay.Bootstrap.y
#print axioms Relay.Bootstrap.right
#print axioms Relay.Bootstrap.left
#print axioms Relay.Bootstrap.state
#print axioms Relay.Bootstrap.rom
#print axioms Relay.Bootstrap.ports
#print axioms Relay.Bootstrap.init
end Relay.Bootstrap
