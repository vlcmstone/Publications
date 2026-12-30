import ArticleDispatchEntry
import ArticleSelect

/- Section 7. Two cuts through one interleaved tape. The head position
   indexes the data stream. The address uses serialized record lengths,
   not the state number. There is no ordering assumption on the cuts. -/
namespace ArticleProjection
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleProducer ArticleMargin ArticleDispatchEntry
open ArticleLookup ArticleSelect
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

theorem lightSucc (k : Nat) : light (k+1)=false::light k := by
  rw [light,z,List.replicate_succ];rfl

theorem heads (pre : Word) (a : Bool) (x v j c : Word) (k : Nat) (lt : pre.length < k) :
    ∃ (xs : List Gap) (l : Word), xs.length=pre.length ∧
      Tape.top (light pre.length) ::
        ray k (pre++a::x) v j c (light pre.length).tail =
      layer xs ++ true::a::l := by
  induction pre generalizing v j c k with
  | nil =>
    obtain _|k := k
    · simp at lt
    exact ⟨[],(ray (k+1) (a::x) v j c []).tail,rfl,rfl⟩
  | cons b pre ih =>
    obtain _|k := k
    · omega
    rw [List.length_cons,lightSucc]
    obtain ⟨xs,l,e,w⟩ := ih v.tail j.tail c.tail k (by simp at lt;omega)
    let g : Gap := ⟨b,Tape.top v,!j.isEmpty,Tape.top j,Tape.top c⟩
    refine ⟨g::xs,l,by simp [e],?_⟩
    change hrow g ++ (Tape.top (light pre.length)::ray k (pre++a::x) v.tail j.tail
      c.tail (light pre.length).tail) = (hrow g ++ layer xs) ++ true::a::l
    rw [w,List.append_assoc]

def atP (k : Nat) (v t j h : Word) :=
  Tape.top v::(!j.isEmpty)::Tape.top j::false::false::Tape.top h::
  ray k t v.tail j.tail [] h.tail

def suffix (k : Nat) (v t j h : Word) :=
  true::Tape.top h::Tape.top t::false::atP k v t.tail j h.tail

theorem cursor (pre v t j h : Word) (k : Nat) :
    ∃ ys : List Lane, ys.length = pre.length ∧
      Tape.top (light pre.length)::Tape.top h::
        ray (pre.length+k+1) t (pre++v) j (light pre.length).tail h.tail =
      lanes ys ++ suffix k v (t.drop pre.length) (j.drop pre.length) (h.drop pre.length) := by
  induction pre generalizing t j h with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact ⟨[],rfl,rfl⟩
  | cons b pre ih =>
    obtain ⟨ys,e,w⟩ := ih t.tail j.tail h.tail
    let g : Lane := ⟨Tape.top h,Tape.top t,b,!j.isEmpty,Tape.top j⟩
    refine ⟨g::ys,by simp [e],?_⟩
    rw [List.length_cons,lightSucc,Nat.succ_add]
    change crow g ++ (Tape.top (light pre.length)::Tape.top h.tail::
      ray (pre.length+k+1) t.tail (pre++v) j.tail (light pre.length).tail h.tail.tail) =
      (crow g ++ lanes ys) ++ _
    rw [w,List.append_assoc]
    simp only [← List.drop_one,List.drop_drop,Nat.add_comm 1]

theorem spans (pre v t j h : Word) (k : Nat) :
    ∃ xs : List Span, xs.map Span.p=pre ∧ atP (pre.length+k) (pre++v) t j h =
      rows xs ++ atP k v (t.drop pre.length) (j.drop pre.length) (h.drop pre.length) := by
  induction pre generalizing t j h with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact ⟨[],rfl,rfl⟩
  | cons b pre ih =>
    obtain ⟨xs,e,w⟩ := ih t.tail j.tail h.tail
    let g : Span := ⟨b,!j.isEmpty,Tape.top j,Tape.top h,Tape.top t⟩
    refine ⟨g::xs,by rw [List.map_cons,e],?_⟩
    rw [List.length_cons,Nat.succ_add]
    change ArticleSelect.row g ++ atP (pre.length+k) (pre++v) t.tail j.tail h.tail =
      (ArticleSelect.row g ++ rows xs) ++ _
    rw [w,List.append_assoc]
    simp only [← List.drop_one,List.drop_drop,Nat.add_comm 1]

variable {n : Nat}
theorem program (P : Program n) (i : Fin (n+1)) :
    ∃ w, code P=address P i ++ (record (P i false) ++ (record (P i true) ++ w)) := by
  let l := List.finRange (n+1)
  have v : i.val < l.length := by simp [l]
  have e : l = l.take i.val ++ i::l.drop (i.val+1) := by
    have d := List.drop_eq_getElem_cons v
    rw [show l[i.val]=i by simp [l]] at d
    exact (List.take_append_drop i.val l).symm.trans (congrArg (l.take i.val ++ ·) d)
  let f := fun j => record (P j false) ++ record (P j true)
  refine ⟨(l.drop (i.val+1)).flatMap f ++ [true],?_⟩
  change l.flatMap f ++ [true]=_
  conv => lhs;rw [e]
  simp only [List.flatMap_append,List.flatMap_cons,f,List.append_assoc]
  rfl

theorem second (a : Option (Action n)) (k : Nat) (v t j h r : Word) :
    ∃ xs : List Span, xs.map Span.p=record a ∧
     Walk (face 387 (atP ((record a).length+k) (record a++v) t j h) r) (8*(record a).length)
       (face 285 (atP k v (t.drop (record a).length) (j.drop (record a).length)
         (h.drop (record a).length)) ((rows xs).reverse ++ r)) := by
  obtain ⟨xs,e,u⟩ := spans (record a) v t j h k
  refine ⟨xs,e,?_⟩
  rw [u]
  exact bypass a xs (Tape.top v) (atP k v (t.drop (record a).length)
    (j.drop (record a).length) (h.drop (record a).length)).tail r e

end
end ArticleProjection
#print axioms ArticleProjection.heads
#print axioms ArticleProjection.cursor
#print axioms ArticleProjection.program
#print axioms ArticleProjection.second
