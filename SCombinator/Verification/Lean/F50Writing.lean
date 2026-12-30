import F50Transfer

/- No precomputed fuel or trace. Right output of the writer is exactly
   its adjusted packet list. Empty tails are allowed. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input Physical Boundaries
open Machine (Eval Large)
open Segment (Seg)
open Packets (a b Packet extra send pad adjusted pack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {p : Packet} {t : List Packet} {u w v y z l r o : List Tree}
variable {s i j k n : Nat} {d : Bool}

def Regular (t : List Packet) :=
  ∀ p ∈ t, Large p.front ∧ ∃ s u, Valid p s u
def due (i : Nat) : List Packet → Prop
  | [] => i=0
  | p::_ => i ≤ p.pre

theorem remit (p : Packet) (t : List Packet) :
    send p t ≤ p.pre-1 ∧ due (send p t) t := by
  cases t with
  | nil => rw [Packets.terminal]; exact ⟨Nat.zero_le _,rfl⟩
  | cons q v => exact Packets.dispatch p q v

theorem blankZero (h : Blank 0 w) : w=[] := by
  generalize e : 0 = i at h
  cases h with
  | nil => rfl
  | cons => omega

theorem addLarge (f : Regular t) (b0 : Bool) (a0 : due i t) :
    Large (pack b0 i t).2 := by
  induction t generalizing b0 i with
  | nil => intro x e; cases e
  | cons p t ih =>
    obtain ⟨h,s,u,g⟩ := f p (by simp)
    obtain ⟨e,k⟩ := remit p t
    have q := (gapSpec (p:=p) a0).2.2
    have c := (rimSpec g.1 e).2
    rw [pack]
    dsimp only
    rw [form]
    exact mergeLarge (mergeLarge q (mergeLarge h c))
      (ih (fun _ m => f _ (List.mem_cons_of_mem _ m)) false k)

theorem charge (f : Valid p s u) (k : i ≤ p.pre) (h : j ≤ p.pre-1)
    (a0 : Blank i v) (q : Blank (p.pre-i-extra p i) w)
    (next : ∀ {y : List Tree}, Blank j y → Eval A l (y++r) d o) :
    Eval A (adjusted p i j ++ l) (v++(w++(a p.post++r))) d o := by
  obtain ⟨x,a1,t1⟩ := (gapSpec k).2.1
  obtain ⟨y,a2,t2⟩ := (rimSpec f.1 h).1
  have b0 := a1.join (a0.join q)
  have := (Packets.supply p i k).1
  rw [show extra p i+(i+(p.pre-i-extra p i))=p.pre by omega] at b0
  rw [form,core,List.append_assoc,List.append_assoc]
  apply t1
  change Eval A _ (x++(v++(w++(a p.post++r)))) _ _
  have g := f.draw b0 (rim p j ++ l) r (t2 l r (next a2))
  simpa only [List.nil_append,List.append_assoc] using g

theorem padded (f : Regular t) (h : due i t) :
    Large (pack false i t).1 ∧ Emit 0 (pack false i t).1 ∧
    ∀ {y : List Tree}, Blank i y → Seg A (pack false i t).2 (y++(pack false i t).1) A [] [] := by
  induction t generalizing i with
  | nil =>
    change i=0 at h
    subst i
    refine ⟨(fun _ e => by cases e),⟨[],.nil,by intro _ _ _ _ e; exact e⟩,?_⟩
    intro y b
    rw [blankZero b]
    intro _ _ _ _ e
    exact e
  | cons p t ih =>
    obtain ⟨_,s,u,g⟩ := f p (by simp)
    obtain ⟨e,k⟩ := remit p t
    obtain ⟨a1,c1,v1⟩ := ih (fun _ m => f _ (List.mem_cons_of_mem _ m)) k
    obtain ⟨a2,c2,v2⟩ := literals (p.pre-i-extra p i)
    obtain ⟨_,c3,v3⟩ := literals p.post
    rw [pack]
    refine ⟨mergeLarge (mergeLarge v2 v3) a1,(c2.join c3).join c1,?_⟩
    intro y z l r d o q
    change Eval A ((adjusted p i (send p t) ++ (pack false (send p t) t).2)++l)
      ((y++((a (p.pre-i-extra p i) ++ a p.post) ++ (pack false (send p t) t).1))++r) d o
    simp only [List.append_assoc]
    apply charge g h e z a2
    intro v f0
    have d0 := v1 f0 l r q
    simpa only [List.append_assoc] using d0

theorem print (f : Regular t) : Eval (op A ((pack true 0 t).1 ++ (pack true 0 t).2))
    [] [] false (pack true 0 t).2 := by
  cases t with
  | nil => exact .miss []
  | cons p t =>
    let j := send p t
    let x := mass A (p.pre-0-extra p 0)
    let w := (pack false j t).1
    let v := (pack false j t).2
    let z := adjusted p 0 j ++ v
    obtain ⟨_,s,u,g⟩ := f p (by simp)
    obtain ⟨e,k⟩ := remit p t
    obtain ⟨a1,c1,v1⟩ := padded (fun _ m => f _ (List.mem_cons_of_mem _ m)) k
    obtain ⟨a2,m,n,mn,b2,c2⟩ := compressed (p.pre-0-extra p 0)
    obtain ⟨_,c3,v3⟩ := literals p.post
    have d0 : Large z := addLarge f true (Nat.zero_le p.pre)
    change Eval (op A (((x ++ a p.post) ++ w) ++ z)) [] [] false z
    apply Machine.install Engine.base (mergeLarge (mergeLarge (mergeLarge a2 v3) a1) d0)
    rw [List.append_nil]
    obtain ⟨y,h,t0⟩ := (c2.join c3).join c1
    apply t0
    change Eval A z (y++(((x++a p.post)++w)++z)) false z
    have a4 := h.join b2
    rw [show n+0+0+m=p.pre-0-extra p 0 by omega] at a4
    have d1 : Eval A (adjusted p 0 j ++ v)
        ([]++((y++x)++(a p.post++(w++z)))) false z := by
      apply charge g (Nat.zero_le _) e Blank.nil a4
      intro q hq
      have q0 := v1 hq [] z (.miss z)
      simpa only [w,v,j,List.append_nil,List.append_assoc] using q0
    simpa only [z,x,List.nil_append,List.append_assoc] using d1

theorem regular (p : Phase) (e : Action) : Regular (plan p e) := by
  intro q h
  have a0 := Safety.plans p e q h
  unfold plan at h
  dsimp only at h
  rcases List.mem_append.mp h with k|k
  · have g : ∀ (i j : Nat) (r : List Line), q ∈ (guards e.dest i j r).1 →
        (∃ z i j, q = ask z i j) := by
      intro i j r
      induction r generalizing i j with
      | nil => intro t; cases t
      | cons x r ih =>
        rw [guards]
        split
        · intro t
          rcases List.mem_cons.mp t with rfl|u
          · exact ⟨_,_,_,rfl⟩
          · exact ih _ _ u
        · exact ih _ _
    obtain ⟨x,i,j,rfl⟩ := g _ _ _ k
    exact ⟨fun _ h => ⟨a0 _ h,(Safety.asked _ _ _).2 _ h⟩,_,_,guardValid _ _ _⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp k
    exact ⟨fun _ h => ⟨a0 _ h,(Safety.lanes _ _ _ _ _).2 _ h⟩,_,_,laneValid _ _ _ _ _⟩

theorem writes : Writes := fun i _ e _ => print (regular i.phase e)

#print axioms Fixed50.Reserves.charge
#print axioms Fixed50.Reserves.padded
#print axioms Fixed50.Reserves.print
#print axioms Fixed50.Reserves.writes
end Fixed50.Reserves
