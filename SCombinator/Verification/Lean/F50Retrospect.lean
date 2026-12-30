import F50Logbook

/- Every prefix of logical successes, followed by any initial run of
   disabled rows, has a physical representative with a readable account. -/
namespace Fixed50.Retrospect
open Bare Bare.Tree Relay Physical Engine Stacks
open Fixed50.Logbook (At missStep winStep)
open Fixed50.Price (Journey wrapped)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {w p z : Word} {js ids : List Nat} {x : Tree}
  {j : Nat} {a b d : List Line}

theorem bypassOfLaws (law : Simulation.Laws) (cut : rows = a ++ b ++ d) (f : ∀ i ∈ b, enabled i s = false)
    (h : At w js (b++d) s x) :
    ∃ k y, b.length ≤ k ∧ Beacon.Trace k x y ∧ At w js d s y := by
  induction b generalizing a x with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,h⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++d) := by simpa [List.append_assoc] using cut
    obtain ⟨n,y,g,r,u⟩ := missStep law pos h (f i (by simp))
    have next : rows = (a++[i]) ++ b ++ d := by simpa [List.append_assoc] using pos
    obtain ⟨m,v,j,t,e⟩ := ih next (fun y c => f y (List.mem_cons_of_mem _ c)) u
    exact ⟨n+m,v,by rw [List.length_cons];omega,r.comp t,e⟩

theorem bypass (cut : rows = a ++ b ++ d) (f : ∀ i ∈ b, enabled i s = false)
    (h : At w js (b++d) s x) :
    ∃ k y, b.length ≤ k ∧ Beacon.Trace k x y ∧ At w js d s y :=
  bypassOfLaws Result.verified cut f h

theorem one (h : At w js rows s x) (g : step s = some (j,u)) :
    ∃ n y, 0 < n ∧ Beacon.Trace n x y ∧ At w (js++[j]) rows u y := by
  obtain ⟨a,i,t,e,es,d,f,k,v,l,rfl,rfl⟩ := Fixed50.first g
  have b : rows = ([] ++ a) ++ i::t := d
  have u : At w js (a++i::t) s x := d ▸ h
  obtain ⟨m,y,_,q,h'⟩ := bypass b f u
  obtain ⟨n,y',pos,r,e'⟩ := winStep Result.verified d h' k v l
  exact ⟨m+n,y',by omega,q.comp r,e'⟩

theorem many (t : Journey s ids u) (h : At w js rows s x) :
    ∃ n y, ids.length ≤ n ∧ Beacon.Trace n x y ∧ At w (js++ids) rows u y := by
  induction t generalizing x js with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,by simpa using h⟩
  | cons a _ ih =>
    obtain ⟨n,y,g,v,k⟩ := one h a
    obtain ⟨m,z,f,l,j⟩ := ih k
    rw [List.append_assoc,List.singleton_append] at j
    exact ⟨n+m,z,by rw [List.length_cons];omega,v.comp l,j⟩

def Visits (t : Tree) (n : Nat) (y : Tree) :=
  Beacon.Trace n t y ∧ orbit t n = some y ∧ LeftmostH.iter t n = some y

theorem reached (t : Journey (start p z) js s)
    (d₀ : rows = a ++ d) (f : ∀ i ∈ a, enabled i s = false) :
    let w := channel p z
    ∃ n y, 13 + js.length + a.length ≤ n ∧
      Visits (seed w) n (wrapped w y) ∧ At w js d s y := by
  let w := channel p z
  obtain ⟨l,g,e,j⟩ := Safety.beginAt w
  have ctrl := Safety.prog rows
  have loaded := Safety.loaded w
  have old : Stack .right (Orientation.bottom controller) (data w) (Safety.body w) :=
    Machine.load (Stacks.bottom ctrl) (Safety.large w)
  have h : At w [] rows (start p z) (Safety.cursor rows (Safety.firstArg w) l) :=
    ⟨_,l,.init w (positive p z),old.shift (Safety.head w)
      ⟨fun _ a => ⟨_,move7 ctrl loaded a⟩,fun _ a => ⟨_,move8 ctrl loaded a⟩⟩,
      g,j,Votes.root w,rfl⟩
  obtain ⟨m,y,k,v,u⟩ := many t h
  have u' : At w js (a++d) s y := d₀ ▸ u
  have pos : rows = ([] ++ a) ++ d := d₀
  obtain ⟨n,r,b,l',u''⟩ := bypass pos f u'
  have ar := Simulation.active (Logbook.forget u'')
  have path := BinaryShell.liftTrace controller (Safety.body w) ((e.comp v).comp l') ar
  have ar' : 3 ≤ LeftmostH.ar (app r (BinaryShell.residue controller (Safety.body w))) :=
    Nat.le_trans ar (Nat.le_succ _)
  have endAr : 3 ≤ LeftmostH.ar (wrapped w r) := Nat.le_trans ar' (Nat.le_succ _)
  have lifted := Boot.liftTrace path ar'
  have lo := lifted.base.endAt
  have head := (LeftmostH.atTime _ _ _ endAr).mpr lo
  exact ⟨1+(2+(10+m+n)),r,by omega,⟨lifted,head,lo⟩,u''⟩

theorem success (t : Journey (start p z) js s) :
    let w := channel p z
    ∃ n y l, Visits (seed w) n (wrapped w (Safety.cursor rows y l)) ∧
      Boundaries.History s (Logbook.archive w js) ∧
      Stack .right (Orientation.bottom controller) (Logbook.archive w js) y ∧
      Beacon.Notes l s.out ∧
      Votes.Seen y (Safety.body w) js rows s.out := by
  obtain ⟨k,_,_,e,y,l,m,h,g,_,b,rfl⟩ := reached t (a:=[]) (d:=rows) rfl (by simp)
  exact ⟨k,y,l,e,m,h,g,b⟩

#print axioms Fixed50.Retrospect.bypass
#print axioms Fixed50.Retrospect.one
#print axioms Fixed50.Retrospect.many
#print axioms Fixed50.Retrospect.reached
#print axioms Fixed50.Retrospect.success
end Fixed50.Retrospect
