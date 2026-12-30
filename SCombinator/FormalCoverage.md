# What the proof checkers read

The [central theorem](Verification/Extensions/Interpreter/ArticleCentral.lean) concerns the 66,552-bit interpreter of §7. Its [source map and verification instructions](Verification/Extensions/Interpreter/README.md) identify a third [proof stream](Certificates/ArticleCentral.ndjson.gz). The earlier existential and conditional results below have distinct scopes.

A [separate corollary](Additional/ArticleAgreement.lean) specializes the completed observations to **every legal producer description**, independently of the choice of a program index. [Check records and the declaration index](ProofRecords.md) distinguish this corollary from the three archived proof streams. It does not assert that a provisional output bit occurs at any particular step.

## Original quantifiers

In [F50Results.lean](Verification/Lean/F50Results.lean), read `Universality` together with `AnswersAt`. The order is

```lean
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
      (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x,
        AnswersAt (tree p (frame c x)) f x) ∧
      ∀ d : Device, Chosen d → ∀ f : Word →. Word, Partrec f ↔
        ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports d (tree p (frame c x)) y
```

The program and input vary inside the fixed encoding of the witness. The reverse implication uses the effective reader, including the case of a partial function undefined everywhere. The other conjunct quantifies over each of the selected completed readers before the function. The compact *reader* namespace in the formal files does not designate the 828-state interpreter.

## Seven roots

The counts include the root itself. Closures overlap. Their union has **16,815 declarations**.

| Declaration under Fixed50 | Closure | Scope |
|---|---:|---|
| Universality | 16,313 | Both directions for partial functions on binary words with the quantified machine above |
| AllTables | 9,398 | Generic branching network for the controller, instantiated on the given machine input |
| LiteralBoundary | 6,198 | Complete-cell agreement at every date in its stated domain |
| SourceRestriction | 5,692 | Domain of the service and a spurious observation outside it |
| Replay.direct | 5,853 | Specializations to the recorded programs, distinct from execution logs |
| WindowProof.direct | 16,470 | Completed readers on the existential machine |
| Eight.showcase | 5,509 | The specified prepared eight-direction witness |

[Direct edges](Verification/Evidence/Dependencies.tsv) · [Assembly and timing receipts](Verification/Evidence/Seven.json) · [Source hashes and imports](Verification/Lean/Order.tsv) · [Transitive index](Verification/Claims.md)

Lean 4.36.0 and Nanoda 0.4.17 checked a 123,376,593-byte stream. Its SHA-256 is `ab4368b2d20b47b9665577f4946beaa1fe5cd95c77b8961a96a94d3b74473e3d`. The recorded independent reads took 58.33 s and 38.95 s respectively. The permitted axioms are propositional extensionality, classical choice and quotient soundness. A second generation matched the first byte for byte. These observations concern the saved stream. Checking a stream does not rebuild Mathlib or verify the translation of English statements into Lean.

## Article map

Page numbers refer to the 77-page manuscript. The [claim index](Verification/Claims.md) gives individual edges and which of the seven roots use each declaration.

| Statement | Relevant formal material | Additional argument |
|---|---|---|
| Theorem 1 and Corollary 2, pp. 4, 17–19, 23–29 | ArticleCentral.main, LiteralBoundary, Certification.timing, Compact.point | Check the paper conventions against the formal definitions. For individual progressive events see the event lemma on p. 28 and Appendix E. The timing argument is on paper |
| Lemmas 3–4, pp. 6, 8 and Proposition 5, p. 12 | Reserves.laws and its dependencies | The consultation presentation and tabulated packet calculations have separate finite checks |
| Proposition 6, p. 15 | AllTables and the simulation laws | Well-formed file, two action copies and valid readings of the selected scans |
| Theorem 7, p. 29 | AnswersAt and the structural and persistence laws in its closure | Apply the simulation to the producer file. An unrestricted infinite path need never expose the answer |
| Theorem 8 and Corollary 9, pp. 30–31 | View.materialVia, PhysicalUnion.union_WVia, PhysicalUnion.atomic_WVia, FrontierProof.hypercubeVia, Cube.cube_distance, SectionProof.prefix_sectionVia | Prescribed events require the preparation hypotheses. The deduction in C.5 for an already disjoint family concerns W alone and has no separate Lean certificate. The strengthened exposure and schedule arguments in C.3 and C.6 have separate status |
| Lemmas 10–13, pp. 56–63 | Queries.recognized, Queries.exactWVia and the 25-entry C.7 index | Fix the queries and impose the site conditions. Reconstruction of an arbitrary tape is outside the claim |
| Theorem 14, pp. 63–68 and Proposition 15, p. 68 | Quadratic.invoiceUsing and TimeScale.inputUsing with the parameters in their types | Additional asymptotics, the precise sweep accounting and the operational sharing analysis use Appendix D |
| Progressive window and the worked example, pp. 70–77 | Separate contracts under Extensions/Progressive and Extensions/Producer | The 53,738-step event test, phase induction, terminal conversion and sharpness arguments are outside the seven roots |

For a useful negative check, inspect [Transfer.lean](Verification/Extensions/Producer/Transfer.lean). Composition requires the adapter and the table realization. Neither follows from the word identity for conversion. [FORMAL-SCOPE.md](Verification/FORMAL-SCOPE.md) records the earlier scope and separates hypotheses from conclusions.

## Supplementary elaborations

The [additional checks](Additional/README.md) include a kernel check of all 558 specified paths and both terminal absences, a word and cost calculation, finite and infinite cut lemmas, and a compiled version of the conditional transfer. These files are outside the seven-root export. The elaboration records concern ArticleTransfer and ArticleCuts in the supplementary directory. They do not certify every declaration in the reference sources. Its adapter and unbounded simulation assumptions remain explicit.


## Intermediate conditional theorem on the particular file

See [the intermediate proof](Verification/Extensions/Reader/README.md) and [the separate stream](Certificates/ArticleDirect.ndjson.gz). Both checkers accepted the latter. The exact initialization walk and the reverse search have no post-loading premise. At this intermediate stage the forward implication assumes a correct primitive recursive compiler and a representation invariant covering enabled and absent instructions. The progressive observation remains a paper proof. The two exports have common dependencies.

## Discharging the premises

| Premise of ArticleDirect.concrete | Evidence for the same compiler and machine |
|---|---|
| Works a and Primrec a | [ArticleShort.effective](Verification/Extensions/Interpreter/ArticleShort.lean) constructs one legal translation with the graph equivalence for every code. |
| AfterLoad | [ArticleAfter.complete](Verification/Extensions/Interpreter/ArticleAfter.lean) proves the initial representation, a positive number of steps for an enabled instruction and closing on absence. |
| Composition | [ArticleCentral.main](Verification/Extensions/Interpreter/ArticleCentral.lean) also proves primitive recursion of the encoded tree and the joint law for completed readings, including the converse. |

The three streams overlap. Do not add their declaration counts. The central stream does not certify every statement of Theorem 1 or the appendices. See the [version record](Revision.md).
