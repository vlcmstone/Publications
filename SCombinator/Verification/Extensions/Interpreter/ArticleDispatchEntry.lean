import ArticleMargin

/- Section 7. A simultaneous description of all eight tracks at the
   dispatch cut. In the word that starts immediately after H we see
   T U P J V followed by O C H of the next column. The markers in
   negative columns delimit an empty interval of length equal to the
   log length. The emitted digits themselves stay in J and V. -/
namespace ArticleDispatchEntry
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleTracks ArticlePair ArticleInput ArticleInitialize
open ArticleProducer ArticleMargin
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def nextRow (t p j v c h : Bool) : Word :=
  [t,false,p,j,v,false,c,h]

def ray : Nat → Word → Word → Word → Word → Word → Word
 | 0,_,_,_,_,_ => []
 | k+1,t,p,j,c,h =>
   nextRow (Tape.top t) (Tape.top p) (!j.isEmpty) (Tape.top j) (Tape.top c) (Tape.top h) ++
     ray k t.tail p.tail j.tail c.tail h.tail

def light (i : Nat) := z i ++ [true]
def shadow (a : Nat) (w : Word) : Word := z a ++ true::(z w.length ++ [true])

variable {n : Nat}
def data (s : State n) := s.left.reverse ++ s.a::s.right
def address (P : Program n) (i : Fin (n+1)) :=
  ((List.finRange (n+1)).take i.val).flatMap (fun j => record (P j false) ++ record (P j true))
def Ready (P : Program n) (s : State n) (k : Nat) : Prop :=
  (data s).length ≤ k ∧ (code P).length ≤ k ∧ s.log.length ≤ k ∧
  (address P s.q).length < k ∧ s.left.length < k

def display (P : Program n) (s : State n) (x : Word) (k : Nat) : C :=
  let c := light (address P s.q).length
  let h := light s.left.length
  ⟨96,Tape.top h,ray k (data s) (code P) s.log c.tail h.tail,
    Tape.top c::true::shadow (52*(code P).length+26*x.length+78) s.log⟩

def R (P : Program n) (x : Word) (s : State n) (u : C) : Prop :=
  ∃ k, Ready P s k ∧ Match (display P s x k) u

def chunk (p t : Bool) := nextRow t p false false false false

theorem lower (v l : Word) (h : Valid v l) (k : Nat) (size : v.length ≤ k) :
    Same (ray k [] v [] [] []) l := by
  induction k generalizing v l with
  | zero =>
    have hv : v=[] := List.length_eq_zero_iff.mp (by omega)
    subst v
    rcases h with rfl|⟨_,rfl⟩
    · exact (blank 4).symm
    · exact .refl []
  | succ k ih =>
    cases v with
    | nil =>
      have e := ih [] [] (.inr ⟨rfl,rfl⟩) (by simp)
      have f := (e.prepend (chunk false false)).trans (blank 8)
      rcases h with rfl|⟨_,rfl⟩
      · exact f.trans (blank 4).symm
      · exact f
    | cons b v =>
      rcases h with rfl|⟨g,_⟩
      · have e := (ih v (spare v) (.inl rfl) (by simpa using size)).prepend (chunk b false)
        cases v <;> exact e
      · contradiction

def view (v x l : Word) :=
  (grid (paint v x) ++ false::false::l.drop (16*x.length)).drop 2

theorem loadedRay (v x l : Word) (h : Valid v l) (k : Nat)
    (a : v.length ≤ k) (b : 2*x.length ≤ k) :
    Same (ray k (Input.raw x) v [] [] []) (view v x l) := by
  induction x generalizing v k l with
  | nil => exact lower v l h k a
  | cons d x ih =>
    rw [List.length_cons] at b
    obtain _|k := k
    · omega
    obtain _|k := k
    · omega
    have e := ih v.tail.tail (l.drop 16) (ArticlePair.write d v l [] h).1 k
      (by simp;omega) (by omega)
    have f := (e.prepend (chunk (Tape.top v.tail) d)).prepend (chunk (Tape.top v) true)
    unfold view at *
    rw [List.drop_drop,show 16+16*x.length=16*(x.length+1) by omega] at f
    cases x <;> exact f

theorem initialData (n : Nat) (x : Word) (v : Word) (k : Nat) :
    ray k (data (initial n x)) v [] [] [] = ray k (Input.raw x) v [] [] [] := by
  cases k <;> cases x <;> rfl

theorem entry (P : Program n) (x : Word) :
    R P x (initial n x) (atHead (code P) x) := by
  let k := (code P).length + 2*x.length + 1
  have addr : address P (initial n x).q = [] := rfl
  have d : (data (initial n x)).length ≤ 2*x.length+1 := by
    have len : (Input.raw x).length = 2*x.length := by
      rw [← (content [] x).1,List.length_map,(content [] x).2.2]
    simp only [data,initial,List.reverse_nil,List.nil_append,List.length_cons,List.length_tail]
    omega
  have a : (code P).length ≤ k := by unfold k;omega
  have b : 2*x.length ≤ k := by unfold k;omega
  refine ⟨k,⟨by omega,a,by simp [initial],?_,?_⟩,?_⟩
  · rw [addr];simp [k]
  · simp [k,initial]
  have z0 := ArticleLayout.state (code P) x
  unfold display
  rw [addr]
  refine ⟨z0.1.symm,z0.2.1.symm,z0.2.2.symm,?_⟩
  change Same (ray k (data (initial n x)) (code P) [] [] []) _
  rw [initialData]
  exact loadedRay (code P) x (spare (code P)) (.inl rfl) k a b

end
end ArticleDispatchEntry
#print axioms ArticleDispatchEntry.loadedRay
#print axioms ArticleDispatchEntry.entry
