import ArticleProjection

/- A genuine run, from every represented dispatch, through the
   presence test of the chosen alternative. The two cuts arise from
   the same ray. This part does not anticipate the next instruction. -/
namespace ArticleDispatchRead
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleProducer ArticleMargin ArticleDispatchEntry
open ArticleLookup ArticleSelect ArticleProjection
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat} (P : Program n) (x : Word) (s : State n)

def dispatch (k : Nat) (pre v : Word) : C :=
  let c := light pre.length
  let h := light s.left.length
  ⟨96,Tape.top h,ray k (data s) (pre++v) s.log c.tail h.tail,
    Tape.top c::true::shadow (52*(code P).length+26*x.length+78) s.log⟩

def cost := 16*s.left.length+8*(address P s.q).length+9

theorem locateProgram (pre v : Word) (k : Nat) (a : pre=address P s.q)
    (lt : s.left.length < pre.length+k+1) :
    ∃ r, Walk (dispatch P x s (pre.length+k+1) pre v) (cost P s)
      (face (readQ s.a)
        (atP k v ((data s).drop pre.length).tail (s.log.drop pre.length)
          ((light s.left.length).drop pre.length).tail) r) := by
  let z0 := shadow (52*(code P).length+26*x.length+78) s.log
  have v0 := heads s.left.reverse s.a s.right (pre++v) s.log (light pre.length).tail
    (pre.length+k+1) (by simpa using lt)
  rw [List.length_reverse] at v0
  obtain ⟨xs,l,u,f⟩ := v0
  obtain ⟨ys,e,g⟩ := cursor pre v (data s) s.log (light s.left.length) k
  let topH := Tape.top ((light s.left.length).drop pre.length)
  let topT := Tape.top ((data s).drop pre.length)
  let remP := (atP k v ((data s).drop pre.length).tail (s.log.drop pre.length)
          ((light s.left.length).drop pre.length).tail).tail
  unfold data at g
  rw [f] at g
  have actual := locate xs ys s.a (Tape.top (light pre.length)) topH topT
    (Tape.top v) l remP z0 g
  rw [u,e] at actual
  refine ⟨false::topT::topH::false::((lanes ys).reverse ++ true::z0),?_⟩
  have same : dispatch P x s (pre.length+k+1) pre v =
      firstH xs s.a l true (Tape.top (light pre.length)) z0 := by
    unfold firstH
    rw [← f];rfl
  rw [same,cost,← a]
  exact actual

def present (a : Option (Action n)) := a.isSome
def total := cost P s + if s.a then 8*(record (P s.q false)).length else 0

theorem read (c : C) (h : R P x s c) :
    ∃ y, Walk c (total P s) y ∧ y.q=285 ∧ y.a=present (P s.q s.a) := by
  obtain ⟨k,r,z⟩ := h
  obtain ⟨w,shape⟩ := ArticleProjection.program P s.q
  let pre := address P s.q
  let b := record (P s.q false)
  let d := record (P s.q true)
  have size := r.2.1
  rw [shape] at size
  simp only [List.length_append] at size
  have ne (op : Option (Action n)) : (record op).length>0 := by
    cases op <;> simp [record]
  have lt : 0 < d.length := ne _
  have eb : 0 < b.length := ne _
  have hd : s.left.length < k := r.2.2.2.2
  obtain ⟨m,rfl⟩ : ∃ m, k=pre.length+(b.length+m)+1 := by
    use k-pre.length-b.length-1
    change pre.length+(b.length+(d.length+w.length)) ≤ k at size
    omega
  obtain ⟨out,g⟩ := locateProgram P x s pre (b++(d++w)) (b.length+m) rfl hd
  have same : display P s x (pre.length+(b.length+m)+1) =
      dispatch P x s (pre.length+(b.length+m)+1) pre (b++(d++w)) := by
    simp only [display,dispatch]
    change Tape.Cfg.mk _ _ (ray _ _ (code P) _ _ _) _ = _
    conv => lhs;arg 3;arg 3;rw [shape]
  rw [same] at z
  have hdigit (op : Option (Action n)) (v : Word) :
      Tape.top (record op ++ v) = present op := by cases op <;> rfl
  unfold total
  cases a : s.a with
  | false =>
    rw [a] at g
    obtain ⟨y,f,eq⟩ := transfer g z
    exact ⟨y,f,eq.1.symm,eq.2.1.symm.trans (hdigit _ _)⟩
  | true =>
    rw [a] at g
    obtain ⟨_,_,u⟩ := second (P s.q false) m (d++w) ((data s).drop pre.length).tail
      (s.log.drop pre.length) ((light s.left.length).drop pre.length).tail out
    obtain ⟨y,f,eq⟩ := transfer (concat g u) z
    exact ⟨y,f,eq.1.symm,eq.2.1.symm.trans (hdigit _ _)⟩

end
end ArticleDispatchRead
#print axioms ArticleDispatchRead.locateProgram
#print axioms ArticleDispatchRead.read
