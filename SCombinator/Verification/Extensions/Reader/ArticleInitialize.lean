import ArticleInput
/- Exact cost and spatial content at the first interpreter consultation.
   Data length, zero digits, and the relative lengths of the two regions
   are unrestricted. -/
namespace ArticleInitialize
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleTracks ArticlePair ArticleInput
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def paint : Word → Word → List PairBits
 | _,[] => []
 | v,b::x => saved v b ++ paint v.tail.tail x

def pad : Word → Nat → Word
 | _,0 => []
 | v,n+1 => Tape.top v :: pad v.tail n

theorem content (v x : Word) :
    (paint v x).map Prod.fst=Input.raw x ∧
    (paint v x).map Prod.snd=pad v (2*x.length) ∧
    (paint v x).length=2*x.length := by
  induction x generalizing v with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b x ih =>
    obtain ⟨u,h,s⟩ := ih v.tail.tail
    rw [paint,List.map_append,List.map_append,u,h,List.length_append,s,
        List.length_cons,show 2*(x.length+1)=2*x.length+2 by omega]
    refine ⟨rfl,rfl,?_⟩
    rw [show (saved v b).length=2 by rfl,Nat.add_comm]

def readTime (i k n : Nat) := (2*i+16*k+46)*n+42*n*n

theorem stream (xs : List PairBits) (i : Nat) (v l x : Word) (h : Valid v l) :
    Walk (pending xs l i x) (readTime i xs.length x.length)
      (pending (xs++paint v x) (l.drop (16*x.length)) (i+26*x.length) []) := by
  induction x generalizing xs v l i with
  | nil =>
    simp only [readTime,paint,List.length_nil,Nat.mul_zero,Nat.add_zero,
      List.append_nil,List.drop_zero]
    exact .done _
  | cons b x ih =>
    obtain ⟨ok,a⟩ := loadPair xs v l h b i x
    have r := concat a (ih (xs++saved v b) (i+26) v.tail.tail (l.drop 16) ok)
    rw [List.append_assoc,List.length_append,show (saved v b).length=2 by rfl,
      List.drop_drop,show 16+16*x.length=16*(x.length+1) by omega,
      show i+26+26*x.length=i+26*(x.length+1) by omega,
      show 2*i+16*xs.length+88+readTime (i+26) (xs.length+2) x.length =
        readTime i xs.length (x.length+1) by
        simp only [readTime,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]; omega] at r
    exact r

def atHead (v x : Word) :=
  loaded (paint v x) ((spare v).drop (16*x.length)) (52*v.length+59+26*x.length)

def total (n m : Nat) := 120*n*n+416*n+290+42*m*m+(104*n+248)*m

theorem timing (n m : Nat) :
    120*n*n+312*n+125+readTime (52*n+59) 0 m+
      (2*(52*n+59+26*m)+16*(2*m)+47) = total n m := by
  simp only [readTime,total,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.mul_assoc]
  omega

theorem initializeTape (v x : Word) (h : v≠[]) :
    Walk (Contract.input 0 (Single.z v x)) (total v.length x.length) (atHead v x) := by
  have a := ArticleLoading.programLoaded v x h
  have b := stream [] (52*v.length+59) v (spare v) x (Or.inl rfl)
  have f := ArticleInput.finish (paint v x) ((spare v).drop (16*x.length))
    (52*v.length+59+26*x.length)
  have r := concat (concat a b) f
  rw [(content v x).2.2,List.length_nil,timing] at r
  exact r

theorem legal (v x : Word) (h : ArticleProducer.Legal v) :
    Walk (Contract.input 0 (Single.z v x)) (total v.length x.length) (atHead v x) := by
  apply initializeTape
  obtain ⟨n,P,rfl⟩ := h
  simp [ArticleProducer.code]

theorem reversible (v x : Word) :
    LogProof.readTape ((paint v x).map Prod.fst)=x := by
  rw [(content v x).1,Input.readRaw]
end
end ArticleInitialize
#print axioms ArticleInitialize.content
#print axioms ArticleInitialize.stream
#print axioms ArticleInitialize.timing
#print axioms ArticleInitialize.initializeTape
#print axioms ArticleInitialize.legal
#print axioms ArticleInitialize.reversible
