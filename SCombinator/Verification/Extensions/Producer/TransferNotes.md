# What the seven roots actually give

This historical comparison concerns only the original seven roots. For the completed readings of the specified file see [the central proof](../Interpreter/README.md). Its proof uses a separate simulation and does not rely on filling in the premises of the prototype below.

The version examined is the scientific ZIP at 69e9b551c2fd678cced6ea0857084427b768322c. All seven declarations are in Lean/F50Results.lean. See also the verbatim types below. The numbers are transitive closure cardinalities including the root, never percentages of the new paper. The integration audit rebuilt the closures from Evidence/Dependencies.tsv (16,815 distinct declarations in the union) and checks 23 useful inclusions. Evidence/Seven.json reports propext, Classical.choice and Quot.sound for each. This is inspection of the historical evidence, not a new kernel run.

| Root number and name in Fixed50 | Closure | Exact use and limitation |
|---|---:|---|
| 1 AllTables | 9,398 | Certification.Multiway quantifies over n, q : Fin n, M : ROM.Machine n and z. Conclusion.Network includes the two initial views, Above for every reduct, schedule correspondence, a search budget, specific Across and Through statements and terminal clauses. Specialize at 828 and the twin machine. No assertion here identifies a producer, or makes all maximal waves progress. |
| 2 Eight.showcase | 5,509 | One seed with 1,403,805 nodes and height 8,427. Layout, front, ranks 256, 1,024 and 1,792, total 6,561, reachability iff inclusion and optimal comparable distances. Unchanged instance. |
| 3 LiteralBoundary | 6,198 | Offset.Domain ∧ Offset.Boundary. The second projection of Domain after q M z gives structural read = CellStream.decode on every date. The first is an iff for the earlier decoder with residual condition (length−26) mod 13 < 4 using Nat subtraction. Boundary includes the two-state obstruction, scanner family and repaired decoding. Use Domain directly. |
| 4 Replay.direct | 5,853 | Replay.Graph. Success on empty, id, right, negation and readback instances plus Growing on the false/false readback seed. No general large-table replay. |
| 5 SourceRestriction | 5,692 | GuardLimit.ValidService for Recorded configurations and GuardLimit.Spurious outside that invariant. Readiness alone cannot justify a scan. This concerns controller service, not the preconditions of Scan.txt. |
| 6 Universality | 16,313 | An existential n,T,q with file q (Blocks.twin T), WordRoot.Program q T Index.interpreter, Primrec₂ (Index.encodeAt p) and two Partrec equivalences on tree p (Index.frame c x). AnswersAt includes Observable.Computes, a measured agreement and a unique joint date. Chosen selects early or complete. No equality to Compact.hex. |
| 7 WindowProof.direct | 16,470 | WindowProof.Claim existentially packages Program, encoding, OneFile, Three and Recorded.Run equivalences. Three quantifies over the two chosen decoders and WindowProof.read on the historical frame. These three completed readers are not the journal, structural answer and progressive window. No inference that two existential roots choose definitionally equal files. |

## Direct reuse for the actual witness

Let T be the deterministic table decoded from the supplied file. Prove the decoder covers exactly 3,312 records, the copies agree, and file 0 (Blocks.twin T) equals the supplied bit sequence, including all initial zero bits. Relate the TeX seed to Physical.atInput 0 (Blocks.twin T) z using F50Bank.lean. In F50Index.lean put v x is the unary width, true, v and x. Standard.input is Input.raw of LinearBridge.literal (RelayStandard.lean, RelayInput.lean). F50Frames.lean Observable.frameEq gives the explicit 13-bit expansion. It is a useful source lemma, not a separately indexed row. The tape argument is exactly

    z v x = Standard.input (Index.put v x) ++ [false,true,true].

There is no equality to Standard.input (Index.frame c x) in general. Append the trailer outside the literal. Use Physical.encoder and primitive recursive list operations for the actual channel. Prove effective code translation separately. The formula for size concerns v, not the numerical source code. Index.framePrim alone does not establish a bound for compile.

Two useful consequences need no reasoning about the producer tape once the table and input are identified.

* Fixed50.LiteralBoundary.1 q M z, second projection, supplies the equality at every step for the complete-cell observer. This is stronger evidence than the source-only convenience name CellStream.allTables. Neither CellStream.allTables nor CellStream.answer is a named dependency in this export. The earlier decoder also agrees on literal results since their lengths are 26+13r. The exact identification of the paper implementation with the corresponding formal decoder still has to be checked.
* Fixed50.AllTables q M z gives the branching contract on this instance. Its application does not turn a deterministic table into a universal branching witness.

## Functional transfer without a second file in the article

Transfer.lean is a proposed proof module with no sorry or new axiom. It has not been elaborated. Its parameters are actual remaining obligations.

1. Extract only Program.source from root 6. This is WordRoot.SourceLaw on an ordinary binary machine A. For each c,x,w it equates the source return on Standard.input (Index.frame c x) with a witness y in Index.interpreter (Index.frame c x) and w=LinearBridge.literal y. Index.evalAt rewrites this to Index.applyCode c x. Standard.recoverWord gives injectivity of literal.
2. Prove Wraps for any such finite A, not by computing its existential witness. A compiler for q,A,c emits a source description. On F₂(x) prepare the virtual input of A from the constant code digits and x as in §7. Simulate its two tape rays by tracks with a marked origin and finite support. Any explicit extent needed for a halt read can be kept as end marks. In state (q',tape) use exactly A's scanned action, no output, and a finite positive block routine. On absence scan the paired raw word to its first absent or zero control, decode the complete literal and send the output in order. Invalid frames can loop silently. SourceLaw guarantees all returns are valid. Thus the event word at producer halt is y iff A returns literal y. No search for the result occurs at compile time. For a fixed finite A only c varies. The theorem supplies existence of such an A, not executable extraction from Prop. The article can instead translate a supplied machine directly. The resulting producer indices need not be identical.
3. Prove Realizes for all legal producer descriptions from the phase, scan and closing lemmas in ../Refinement.md. Instantiate halts with the actual finite source relation, not a predicate defined through a reader. Prove valid for the compiler image. compose now gives precisely the raw graph on z. This is the substantial new work, along with Wraps and the physical event lemma.
4. Instead of reusing WordRoot.lift unchanged (its input is different), instantiate Result.tapeOfLaws Reserves.laws and Coverage.tape Reserves.laws at this z. They yield JointGraph.Both and Numeric.sync for Parity.encoded. Assembly.timing then Observable.output recover Observable.Computes, including the unrestricted graph and persistence. The file-independent half of WordRoot.lift is all that is needed. This avoids reliance on an unindexed convenience theorem.
5. Index.allPrograms gives the equivalence for every partial word function. For the reverse inclusion compare the two decoded graphs on the very same seed for each x and use Part.ext. No injectivity of encodings of machines or equality of clocks between machines is required. For arbitrary legal producers outside the image use effective source simulation to halt instead.
6. Extend the finite source relation to labelled steps and cuts. The physical change of right extent must be matched to the observed 33/63 event with its recognition before return. This is independent of completed decoding. Prove no false events during loading, conversion, drain and terminal, finite cuts through the last dispatch and cofinality only for infinite runs. Then discharge JointOutput.common or a finite-domain replacement from ../Certification.md. None of the seven roots gives this progressive component for free.

## Coverage by evidence level

| Class | Content |
|---|---|
| A, generic historical | Simulation.source with Reserves.laws, complete-cell equality from LiteralBoundary, AllTables on well-typed machines |
| B, particular historical | The existential functional specialization and historical frames, finite replay and cube witnesses |
| C, conditional | tapeOfLaws, Coverage.tape, Assembly.timing and Observable.output after proving the actual raw graph. Separate source-level drafts such as JointOutput.Cuts require their own build. |
| D, mathematical proof | Producer compilation, eight-field invariant, domain restrictions, conversion variant, cut and intermediate-time argument, terminal asymptotics |
| E, new formal work | Actual file identity, adapter, machine and labelled event simulation, unbounded domains, progressive agreement and identification of exact paper encodings. Check Transfer.lean in a separate build. |
| F, finite exhaustive | All walks of the guarded listing against this table. No quantification over unproved tape hypotheses. |
| G, instance evidence | 60 reference runs, additional finite cases, dirty converter inputs and limited prefixes. No empirical inference of divergence. |

## Dependency lookup

Root numbers concatenated in the last column. Membership is transitive, not a claim that the root projects to the named theorem.

| Row | Declaration | Roots |
|---:|---|---|
| 1660 | Relay.Standard.input | 367 |
| 1665 | Fixed50.WordRoot.SourceLaw | 67 |
| 5352 | Fixed50.Physical.atInput | 1234567 |
| 10070 | Fixed50.Index.interpreterRec | 67 |
| 11094 | Fixed50.Simulation.source | 13467 |
| 11239 | Fixed50.Result.tapeOfLaws | 13467 |
| 11720 | Fixed50.Coverage.onColumn | 3467 |
| 11721 | Fixed50.Coverage.tape | 467 |
| 11784 | Relay.Standard.recoverWord | 67 |
| 11837 | Fixed50.Observable.output | 67 |
| 12088 | Fixed50.Physical.encoder | 67 |
| 12177 | Fixed50.Index.framePrim | 67 |
| 12187 | Fixed50.Index.evalAt | 67 |
| 12189 | Fixed50.WordRoot.Program.source | 67 |
| 12239 | Fixed50.CellStream.simultaneous | 367 |
| 12920 | Fixed50.Index.indexOf | 67 |
| 12924 | Fixed50.Index.resultOf | 67 |
| 12925 | Fixed50.Index.sectionRec | 67 |
| 12926 | Fixed50.Index.allPrograms | 67 |
| 15865 | Fixed50.Index.exactIndex | 67 |
| 16305 | Fixed50.Reserves.laws | 1234567 |
| 16314 | Fixed50.Offset.Domain | 3 |
| 16346 | Fixed50.Offset.domain | 3 |

## Exact historical root types

The short aliases below are expanded in F50Certification, F50OffsetAudit, F50GuardLimit, F50ReplayFacts, F50PatternClock and F50Network. Names use the opens of F50Results.lean.

```lean
theorem Universality :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x,
        AnswersAt (tree p (frame c x)) f x) ∧
      ∀ d : Device, Chosen d → ∀ f : Word →. Word, Partrec f ↔
        ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports d (tree p (frame c x)) y

theorem AllTables : Certification.Multiway

theorem LiteralBoundary : Offset.Domain ∧ Offset.Boundary

theorem Replay.direct : Replay.Graph

theorem SourceRestriction : GuardLimit.ValidService ∧ GuardLimit.Spurious

theorem WindowProof.direct : WindowProof.Claim

-- namespace Fixed50.Eight
theorem showcase :
    SizeH.nodes x=1403805 ∧ height x=8427 ∧
    ∃ (a : Tree) (f : Mask → Tree),
      Path x a ∧ Layout ids a f ∧ LastClock.SetUp frontier a f ∧
      Subtree.Seen frontier f ∧
      Count f (rank 0) 256 ∧ Count f (rank 1) 1024 ∧ Count f (rank 2) 1792 ∧
      Count f (fun _ => true) 6561 ∧
      ∀ b c, (Path (f b) (f c) ↔ Incl ids b c) ∧
        (Incl ids b c → Cost (gap ids b c) (f b) (f c) ∧
          ∀ k, Cost k (f b) (f c) → gap ids b c ≤ k)
```
