import F50Layers

namespace Fixed50.Initial
open Bare Bare.Tree Relay Physical Boundaries
open Input (A B G)
open Packets (a b)
open Access (Fetch Port)
open Bottom (shared image programTail tape)
open Digits (Skip skipBoth)
open Hold (reach whole)
open Header (before)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def headPart := (guards .load 0 0 rows).1.flatMap Packets.rawPacket ++ a 46
def bank (w : Word) :=
  whole 14 ++ a 5 ++ whole 25 ++ whole 5 ++ whole 3 ++ whole 10 ++ [A] ++ shared .balanced [] w
def toLane (j : Nat) := b (off .load j) ++ [G]

theorem layout :
    initial = headPart ++ (whole 14 ++ a 5 ++ whole 25 ++ whole 5 ++ whole 3 ++ whole 10) := by
  rfl'
theorem decomposition (w : Word) : data w = headPart ++ bank w := by
  simp only [data,front,layout,back,bank,shared,image,programTail,tape,digits,
    List.flatMap_nil,List.nil_append,List.append_assoc]

theorem skip : Skip headPart 50 := Segment.via 841 (by constructor <;> rfl')
theorem link (j : Nat) : Segment.Seg A (addressOf .load j) headPart A (toLane j) [] := by
  intro l r bit out g
  change Machine.Eval A ((b (50 + off .load j) ++ [G]) ++ l) (headPart ++ r) bit out
  rw [b,List.replicate_add]
  have t := skip (toLane j ++ l) r g
  change Machine.Eval A (b 50 ++ (toLane j ++ l)) (headPart ++ r) bit out at t
  simpa only [toLane,b,List.append_assoc] using t

theorem first : Skip (whole 14 ++ a 5) 7 := skipBoth (Hold.pass 14) (Hold.repeatA 5)
variable (w : Word)
theorem y : Fetch (bank w) (toLane 0) (shared .balanced [] w) := by
  have g := reach 13 (content:=shared .balanced [] w)
    (skipBoth (Hold.repeatA 5) (skipBoth (Hold.pass 25)
      (skipBoth (Hold.pass 5) (skipBoth (Hold.pass 3) (Hold.pass 10)))))
  simp only [bank,List.append_assoc,List.singleton_append] at g ⊢
  exact g
theorem right : Fetch (bank w) (toLane 1) (tape .balanced w) := by
  have s := skipBoth (skipBoth (Hold.pass 5) (skipBoth (Hold.pass 3) (Hold.pass 10)))
    (Bottom.skipToTape .balanced [])
  have g := before first (reach 24 (content:=tape .balanced w) s)
  simp only [bank,shared,image,programTail,List.append_assoc,List.singleton_append] at g ⊢
  exact g
theorem left : Fetch (bank w) (toLane 2) (shared .balanced [] w) := by
  have g := before first (before (Hold.pass 25)
    (reach 4 (content:=shared .balanced [] w) (skipBoth (Hold.pass 3) (Hold.pass 10))))
  simp only [bank,List.append_assoc,List.singleton_append] at g ⊢
  exact g
theorem state : Fetch (bank w) (toLane 3) (shared .balanced [] w) := by
  have g := before first (before (Hold.pass 25) (before (Hold.pass 5)
    (reach 2 (content:=shared .balanced [] w) (Hold.pass 10))))
  simp only [bank,List.append_assoc,List.singleton_append] at g ⊢
  exact g
theorem rom : Fetch (bank w) (toLane 4) (image .balanced [] w) := by
  have g := before first (before (Hold.pass 25) (before (Hold.pass 5) (before (Hold.pass 3)
    (reach 9 (content:=image .balanced [] w) Bottom.skipInternal))))
  simp only [bank,shared,List.append_assoc,List.singleton_append] at g ⊢
  exact g
theorem ports : PortsAt (.load [] w) (bank w) toLane := by
  obtain ⟨rear,romEnd,inner⟩ := Bottom.initial .balanced [] w
  intro j u
  match j with
  | 0 => exact ⟨_,inner,y w⟩
  | 1 => exact ⟨_,rear,right w⟩
  | 2 => exact ⟨_,inner,left w⟩
  | 3 => exact ⟨_,inner,state w⟩
  | 4 => exact ⟨_,romEnd,rom w⟩
  | k+5 => omega

theorem init (h : Questions .load headPart toLane) : Boundaries.Initial := by
  intro r v
  rw [decomposition]
  exact ⟨fun j u => Access.forward (ports r j u) (link j),verify (s:=.load [] r) h (ports r) v⟩

#print axioms Fixed50.Initial.layout
#print axioms Fixed50.Initial.decomposition
#print axioms Fixed50.Initial.skip
#print axioms Fixed50.Initial.link
#print axioms Fixed50.Initial.first
#print axioms Fixed50.Initial.y
#print axioms Fixed50.Initial.right
#print axioms Fixed50.Initial.left
#print axioms Fixed50.Initial.state
#print axioms Fixed50.Initial.rom
#print axioms Fixed50.Initial.ports
#print axioms Fixed50.Initial.init
end Fixed50.Initial
