import RouteSerial
namespace RouteCPU
open RouteSerial ReadoutH
open Tape (top)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
structure State where
  pc : Nat
  x : Bits
  y : Bits
  r : Bits
  l : Bits
  q : Bits
  z : Bits
  o : Bits

/-- Program counters index the first of the enabled block of rows.
    A pop of an empty register cannot make a step. Only pc 50 accepts. -/
def tick (s : State) : Option State :=
  let ⟨i,x,y,r,l,q,z,o⟩ := s
  match i with
  | 0 => x.head?.map fun b => ⟨if b then 2 else 5,x.tail,y,r,l,q,z,o⟩
  | 2 => x.head?.map fun b => ⟨4,x.tail,y,b::r,l,q,z,o⟩
  | 4 => some ⟨0,x,y,true::r,l,q,z,o⟩
  | 5 => some ⟨7,x,y,r,l,top r::q,z,o⟩
  | 7 => match q with
    | [] => some ⟨13,x,y,r,l,[],z,o⟩
    | false::u => some ⟨7,x,y,r,l,u,true::z,o⟩
    | true::u => some ⟨10,x,y,r,l,u,z,o⟩
  | 10 => some ⟨11,x,y,r,l,false::q,z,o⟩
  | 11 => match z with
    | [] => some ⟨15,x,y,r,l,q,[],o⟩
    | _::u => some ⟨11,x,y,r,l,true::q,u,o⟩
  | 13 => match z with
    | [] => some ⟨25,x,y,r,l,q,[],o⟩
    | _::u => some ⟨13,x,y,r,l,q,u,o⟩
  | 15 => x.head?.map fun b => ⟨if b then 17 else 7,x.tail,b::y,r,l,q,z,o⟩
  | 17 => x.head?.map fun b => ⟨19,x.tail,b::y,r,l,q,z,o⟩
  | 19 => x.head?.map fun b => ⟨21,x.tail,b::y,r,l,q,z,o⟩
  | 21 => x.head?.map fun b => ⟨if b then 23 else 7,x.tail,b::y,r,l,q,z,o⟩
  | 23 => x.head?.map fun b => ⟨21,x.tail,b::y,r,l,q,z,o⟩
  | 25 => x.head?.map fun b => ⟨if b then 27 else 45,x.tail,b::y,r,l,q,z,o⟩
  | 27 => some ⟨29,x,y,r.tail,l,q,z,o⟩
  | 29 => x.head?.map fun b => ⟨if b then 33 else 31,x.tail,b::y,r,l,q,z,o⟩
  | 31 => x.head?.map fun b => if b then ⟨38,x.tail,b::y,r,false::l,q,z,o⟩
                              else ⟨35,x.tail,b::y,false::r,l,q,z,o⟩
  | 33 => x.head?.map fun b => if b then ⟨38,x.tail,b::y,r,true::l,q,z,o⟩
                              else ⟨35,x.tail,b::y,true::r,l,q,z,o⟩
  | 35 => some ⟨38,x,y,top l::r,l.tail,q,z,o⟩
  | 38 => x.head?.map fun b => ⟨if b then 40 else 42,x.tail,b::y,r,l,q,z,o⟩
  | 40 => x.head?.map fun b => ⟨38,x.tail,b::y,r,l,b::q,z,o⟩
  | 42 => match y with
    | [] => some ⟨5,x,[],r,l,q,z,o⟩
    | b::u => some ⟨42,b::x,u,r,l,q,z,o⟩
  | 45 => if top r then some ⟨47,x,y,r.tail,l,q,z,o⟩ else some ⟨50,x,y,r,l,q,z,o⟩
  | 47 => some ⟨if r.isEmpty then 50 else 45,x,y,r.tail,l,q,z,o++[top r]⟩
  | _ => none

inductive Steps : State → Nat → State → Prop
 | nil (s) : Steps s 0 s
 | go {a b c k} : tick a = some b → Steps b k c → Steps a (k+1) c
variable {a b c d : State} {i j : Nat}
theorem Steps.cat (h : Steps a i b) (g : Steps b j c) : Steps a (i+j) c := by
  induction h with
  | nil => simpa using g
  | go u _ ih => rw [Nat.succ_add]; exact .go u (ih g)
theorem Steps.compare (h : Steps a i b) (g : Steps a j c) (stop : tick c = none) :
    i ≤ j ∧ Steps b (j-i) c := by
  induction h generalizing j with
  | nil => exact ⟨by omega,by simpa using g⟩
  | go e _ ih =>
    cases g with
    | nil => rw [stop] at e; contradiction
    | go f t =>
      rw [e] at f
      cases f
      exact ⟨by have := (ih t).1; omega,by simpa using (ih t).2⟩
theorem Steps.unique (h : Steps a i b) (g : Steps a j c) (hb : tick b = none)
    (hc : tick c = none) : b = c := by
  obtain ⟨l,u⟩ := h.compare g hc
  have v := (g.compare h hb).1
  rw [show j-i=0 by omega] at u
  cases u; rfl
def Halt (s : State) (w : Bits) := s.pc = 50 ∧ s.o = w
theorem terminal {w : Bits} (g : Halt a w) : tick a = none := by
  rcases a with ⟨p,x,y,r,l,q,z,o⟩
  obtain ⟨h,_⟩ := g
  change p = 50 at h
  subst p; rfl

variable (x y r l q z o : Bits)
theorem load (w : Bits) :
   Steps ⟨0,frame w ++ x,y,r,l,q,z,o⟩ (3*w.length+1)
     ⟨5,x,y,w.reverse.flatMap (fun b => [true,b]) ++ r,l,q,z,o⟩ := by
  induction w generalizing r with
  | nil => exact .go rfl (.nil _)
  | cons b w ih =>
    rw [List.reverse_cons,List.flatMap_append,List.append_assoc,List.length_cons,Nat.mul_succ]
    exact .go rfl (.go rfl (.go rfl (ih (true::b::r))))
theorem restore :
   Steps ⟨42,x,y,r,l,q,z,o⟩ (y.length+1) ⟨5,y.reverse++x,[],r,l,q,z,o⟩ := by
  induction y generalizing x with
  | nil => exact .go rfl (.nil _)
  | cons b y ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact .go rfl (ih (b::x))
theorem pairs (w : Bits) :
   Steps ⟨38,frame w ++ x,y,r,l,q,z,o⟩ (frame w).length
     ⟨42,x,(frame w).reverse++y,r,l,w.reverse++q,z,o⟩ := by
  induction w generalizing y q with
  | nil => exact .go rfl (.nil _)
  | cons b w ih =>
    simp only [frame,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .go rfl (.go rfl (ih (b::true::y) (b::q)))
theorem scanDigits (w : Bits) :
   Steps ⟨21,frame w ++ x,y,r,l,q,z,o⟩ (frame w).length
     ⟨7,x,(frame w).reverse++y,r,l,q,z,o⟩ := by
  induction w generalizing y with
  | nil => exact .go rfl (.nil _)
  | cons b w ih =>
    simp only [frame,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .go rfl (.go rfl (ih (b::true::y)))
theorem skip {n : Nat} (p : Fin n) (e : Entry n) :
   Steps ⟨15,encode p e ++ x,y,r,l,q,z,o⟩ (encode p e).length
     ⟨7,x,(encode p e).reverse++y,r,l,q,z,o⟩ := by
  cases e with
  | none => exact .go rfl (.nil _)
  | some e =>
    obtain ⟨j,w,d⟩ := e
    simp only [encode,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .go rfl (.go rfl (.go rfl (scanDigits x (d::w::true::y) r l q z o _)))
#print axioms Steps.compare
#print axioms load
#print axioms restore
#print axioms pairs
#print axioms skip
end RouteCPU
