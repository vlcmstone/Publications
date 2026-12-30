# Proof records and declaration index

Use [Reading order](ReadingOrder.md) for a first reading and [Formal coverage](FormalCoverage.md) for the quantifiers. This index follows the [77-page paper](Manuscript.pdf). Each line number refers to the source in this edition. The printed page number also works in viewers that ignore page fragments.

## Three archived proof streams

[Machine-readable records](Certificates/Streams.json) give the two export digests, compressed sizes and digests, actual axioms, tool revisions and hashes, module manifests, root order and the hashes of both recorded checker outputs. Each pair of generations agreed. The two checkers read the same uncompressed bytes. These counts overlap. A dependency can support a theorem without formalizing every statement on the corresponding page.

| Set | Download | Declarations | Expressions | Source order after the [base](Verification/Lean/Order.tsv) | Recorded evidence |
|---|---|---:|---:|---|---|
| O | [F50Results](Certificates/F50Results.ndjson.gz) | 16,815 | 2,204,990 | Base only | [Recorded checks](Verification/Evidence/Seven.json) |
| I | [ArticleDirect](Certificates/ArticleDirect.ndjson.gz) | 9,400 | 934,504 | [Order](Verification/Extensions/Reader/ArticleOrder.tsv) | [Recorded checks](Verification/Extensions/Reader/ArticleDirect.json) |
| C | [ArticleCentral](Certificates/ArticleCentral.ndjson.gz) | 14,123 | 1,498,776 | [Order](Verification/Extensions/Interpreter/Order.tsv) | [Lean](Verification/Extensions/Interpreter/centralKernel.txt) and [Nanoda](Verification/Extensions/Interpreter/centralNanoda.txt) |

Stream O concerns an existential interpreter and six related statements. Stream I assumes a working primitive recursive compiler and the post-loading simulation. Its 9,400 entries include one outside the 9,399-entry root dependency set. Stream C proves the law for the specified 828-state file. Both auxiliary roots of C are already dependencies of its first root. Build C using the interleaved order of all 78 extension modules once.

## Printed results

Theorem and lemma numbers link to the page on which each statement starts. Some PDF viewers open the first page instead.

[1](Manuscript.pdf#page=4) · [2](Manuscript.pdf#page=4) · [3](Manuscript.pdf#page=6) · [4](Manuscript.pdf#page=8) · [5](Manuscript.pdf#page=12) · [6](Manuscript.pdf#page=15) · [7](Manuscript.pdf#page=29) · [8](Manuscript.pdf#page=30) · [9](Manuscript.pdf#page=31) · [10](Manuscript.pdf#page=57) · [11](Manuscript.pdf#page=58) · [12](Manuscript.pdf#page=60) · [13](Manuscript.pdf#page=61) · [14](Manuscript.pdf#page=63) · [15](Manuscript.pdf#page=68)

The local lemmas in C.7 justify the finite query construction on paper. Proposition 15 concerns the shared implementation. The cost declarations below do not certify its operational analysis.

## Roots and dependencies

The last column of the page index lists the individual roots whose exported terms or types use the entry, including each root itself. A dash means that the entry is a source reference outside those closures. A1 is a separate, source-level corollary with its own [check record](Additional/Checks.json). It does not change the three archived exports.

- **O1** [Fixed50.Universality](#fixed50universality)
- **O2** [Fixed50.AllTables](#fixed50alltables)
- **O3** [Fixed50.LiteralBoundary](#fixed50literalboundary)
- **O4** [Fixed50.SourceRestriction](#fixed50sourcerestriction)
- **O5** [Fixed50.Replay.direct](#fixed50replaydirect)
- **O6** [Fixed50.WindowProof.direct](#fixed50windowproofdirect)
- **O7** [Fixed50.Eight.showcase](#fixed50eightshowcase)
- **I1** [ArticleDirect.concrete](#articledirectconcrete)
- **C1** [ArticleCentral.main](#articlecentralmain)
- **C2** [ArticleAfter.complete](#articleaftercomplete)
- **C3** [ArticleShort.effective](#articleshorteffective)
- **A1** [ArticleAgreement.completed](#articleagreementcompleted)

## Page index

| Result and page | Declaration | Interpretation or required hypothesis | Roots |
|---|---|---|---|
| [Thm 1, p. 4](Manuscript.pdf#page=4) | [Fixed50.AnswersAt](Verification/Lean/F50Results.lean#L23) | One tree, a record at any date and a common commitment date when defined | O1, I1, C1, A1 |
| [Thm 1, p. 4](Manuscript.pdf#page=4) | [Fixed50.Universality](Verification/Lean/F50Results.lean#L29) | The original existential choice of machine precedes the function | O1 |
| [Thm 1, p. 4](Manuscript.pdf#page=4) | [ArticleMain.Law](Verification/Extensions/Reader/ArticleMain.lean#L45) | Legal compiler, raw literal graph, joint and per-device converses | I1, C1 |
| [Thm 1, p. 4](Manuscript.pdf#page=4) | [ArticleTarget.Goal](Verification/Extensions/Interpreter/ArticleTarget.lean#L15) | Precisely the proposition, even if the proof states the type directly | — |
| [Thm 1, p. 4](Manuscript.pdf#page=4) | [ArticleCentral.main](Verification/Extensions/Interpreter/ArticleCentral.lean#L13) | C2, C3 and the conditional construction for one compiler | C1 |
| [Thm 1, converse, p. 4](Manuscript.pdf#page=4) | [ArticleConverse.family](Verification/Extensions/Reader/ArticleConverse.lean#L20) | The converse uses effective encoding and a chosen completed reader | I1, C1 |
| [Lemma 3 (also pp. 8, 12), p. 6](Manuscript.pdf#page=6) | [Fixed50.Reserves.laws](Verification/Lean/F50StructuralBank.lean#L57) | Physical simulation laws for the five stores | O1, O2, O3, O4, O5, O6, O7, I1, C1, A1 |
| [Prop 6, p. 15](Manuscript.pdf#page=15) | [ArticleReaders.tree](Verification/Extensions/Reader/ArticleReaders.lean#L18) | Fixed constructor applied to a producer and input | I1, C1, A1 |
| [Prop 6, p. 15](Manuscript.pdf#page=15) | [ArticlePhysical.seedSize](Verification/Extensions/Reader/ArticlePhysical.lean#L122) | Size of the concrete encoding | — |
| [§7, p. 17](Manuscript.pdf#page=17) | [ArticlePhysical.machine](Verification/Extensions/Reader/ArticlePhysical.lean#L18) | Two transitions per state from the supplied data | I1, C1, C2, A1 |
| [§7, p. 17](Manuscript.pdf#page=17) | [ArticlePhysical.physicalFile](Verification/Extensions/Reader/ArticlePhysical.lean#L117) | Length of the serialized file | — |
| [§7, p. 17](Manuscript.pdf#page=17) | [ArticleGraph.Works](Verification/Extensions/Reader/ArticleGraph.lean#L29) | One compiler must handle every code and every input | I1, C1, C3 |
| [§7, p. 18](Manuscript.pdf#page=18) | [ArticleShort.effective](Verification/Extensions/Interpreter/ArticleShort.lean#L23) | Works and primitive recursion for that same translation | C1, C3 |
| [§7, p. 18](Manuscript.pdf#page=18) | [ArticleShort.main](Verification/Extensions/Interpreter/ArticleShort.lean#L27) | The remaining premise here is AfterLoad | C1 |
| [§7, p. 18](Manuscript.pdf#page=18) | [ArticleCore.bisect](Verification/Extensions/Reader/ArticleCore.lean#L35) | Positive walks consume the remaining move budget | I1, C1, A1 |
| [§7, p. 18](Manuscript.pdf#page=18) | [ArticleCore.implemented](Verification/Extensions/Reader/ArticleCore.lean#L71) | From the post-loading invariant to realization | I1, C1, A1 |
| [§7, p. 18](Manuscript.pdf#page=18) | [ArticleGraph.graphRule](Verification/Extensions/Reader/ArticleGraph.lean#L48) | Legal descriptions only, independent of how they were obtained | A1 |
| [§8, p. 19](Manuscript.pdf#page=19) | [Fixed50.Observable.Computes](Verification/Lean/F50Observable.lean#L50) | Success and absence of false signals are separate fields | O1, O6, I1, C1, A1 |
| [§9, p. 23](Manuscript.pdf#page=23) | [Fixed50.Compact.Chosen](Verification/Lean/F50Compact.lean#L19) | Early and complete-cell filters only | O1, O6, I1, C1, A1 |
| [Cor 2, completed words, p. 4](Manuscript.pdf#page=4) | [Fixed50.Compact.point](Verification/Lean/F50Compact.lean#L26) | Compare completed observations on the very same record | O1, O6, I1, C1, A1 |
| [§9, p. 23](Manuscript.pdf#page=23) | [Fixed50.Compact.AtDate](Verification/Lean/F50Compact.lean#L51) | Equality at commitment and along subsequent records | O1, O6, I1, C1, A1 |
| [§9, p. 23](Manuscript.pdf#page=23) | [Fixed50.LiteralBoundary](Verification/Lean/F50Results.lean#L69) | The complete-cell domain and its boundary matter | O3, I1, C1, A1 |
| [§9, p. 24](Manuscript.pdf#page=24) | [Fixed50.WindowProof.direct](Verification/Lean/F50Results.lean#L77) | Completed readings on the existential machine | O6 |
| [Event lemma, p. 28](Manuscript.pdf#page=28) | [ArticleWindow.fullWriter](Verification/Extensions/Reader/ArticleWindow.lean#L59) | A physical trace, substitution and length hypotheses are required | — |
| [Event lemma, p. 28](Manuscript.pdf#page=28) | [JointOutput.Cuts](Verification/Extensions/Reader/ArticleCuts.lean#L86) | The segment relation is an input to the structure | — |
| [Event lemma, p. 28](Manuscript.pdf#page=28) | [JointOutput.between](Verification/Extensions/Reader/ArticleCuts.lean#L151) | Only after the cut hypotheses hold | — |
| [Thm 7, p. 29](Manuscript.pdf#page=29) | [ArticleDirect.readers](Verification/Extensions/Reader/ArticleDirect.lean#L20) | One raw graph equivalence supplies the completed readings | I1, C1, A1 |
| [Thm 7, p. 29](Manuscript.pdf#page=29) | [ArticleDirect.answers](Verification/Extensions/Reader/ArticleDirect.lean#L56) | The same tree and a unique date on defined inputs | I1, C1 |
| [Thm 7, p. 29](Manuscript.pdf#page=29) | [ArticleAgreement.completed](Additional/ArticleAgreement.lean#L14) | For each legal producer, with no simulation premise | A1 |
| [§10, p. 29](Manuscript.pdf#page=29) | [Fixed50.SourceRestriction](Verification/Lean/F50Results.lean#L72) | Restrictions and spurious observations outside the service domain | O4 |
| [Thm 8, p. 30](Manuscript.pdf#page=30) | [Fixed50.AllTables](Verification/Lean/F50Results.lean#L67) | The network with its stated source and observation restrictions | O2 |
| [Cor 9, p. 31](Manuscript.pdf#page=31) | [Fixed50.Eight.showcase](Verification/Lean/F50Results.lean#L98) | A prepared eight-direction witness, not a simultaneous execution | O7 |
| [§12, p. 32](Manuscript.pdf#page=32) | [ArticleDirect.concrete](Verification/Extensions/Reader/ArticleDirect.lean#L87) | Intermediate conditional theorem | I1, C1 |
| [§12, p. 33](Manuscript.pdf#page=33) | [Fixed50.Replay.direct](Verification/Lean/F50Results.lean#L75) | Programs specialized in Lean, separate from the recorded runs | O5 |
| [C.3, p. 49](Manuscript.pdf#page=49) | [Fixed50.View.materialVia](Verification/Lean/F50Lawful.lean#L121) | A reachable tree and a patch | O1, O2, O6 |
| [C.4, p. 51](Manuscript.pdf#page=51) | [Fixed50.PhysicalUnion.union_WVia](Verification/Lean/F50Lawful.lean#L1367) | Disjoint physical occurrences and W | O1, O2, O6 |
| [C.4, p. 51](Manuscript.pdf#page=51) | [Fixed50.PhysicalUnion.atomic_WVia](Verification/Lean/F50Lawful.lean#L1393) | One physical contraction | O1, O2, O6 |
| [C.5, p. 52](Manuscript.pdf#page=52) | [Fixed50.FrontierProof.hypercubeVia](Verification/Lean/F50Lawful.lean#L829) | Prepared frontier under the stated admissibility hypotheses | O1, O2, O6 |
| [C.5, p. 52](Manuscript.pdf#page=52) | [Fixed50.Cube.cube_distance](Verification/Lean/F50Cube.lean#L174) | Comparable masks within a layout and directed distance | O1, O2, O6, O7 |
| [C.5, p. 53](Manuscript.pdf#page=53) | [Fixed50.SectionProof.prefix_sectionVia](Verification/Lean/F50Lawful.lean#L2188) | An ordered section above the starting reduct | O1, O2, O6 |
| [Lemmas 10–13 (pp. 57, 58, 60, 61), p. 57](Manuscript.pdf#page=57) | [Fixed50.Queries.recognized](Verification/Lean/F50Queries.lean#L77) | Fixed finite query and positive size | O1, O2, O6 |
| [C.7, p. 56](Manuscript.pdf#page=56) | [Fixed50.Queries.exactWVia](Verification/Lean/F50Lawful.lean#L354) | Formal local query conditions, not all reconstruction arguments | O1, O2, O6 |
| [Thm 14, p. 63](Manuscript.pdf#page=63) | [Fixed50.Quadratic.invoiceUsing](Verification/Lean/F50TimeLaws.lean#L258) | Journey and charges in the formal statement | O1, O6 |
| [D.3, p. 67](Manuscript.pdf#page=67) | [Fixed50.TimeScale.inputUsing](Verification/Lean/F50TimeLaws.lean#L391) | Requires the program relation, not the entire cost table | O1, O6 |
| [E, p. 70](Manuscript.pdf#page=70) | [ArticleFinal.AfterLoad](Verification/Extensions/Reader/ArticleFinal.lean#L14) | Initial representation, enabled step and closing | I1, C1, C2, A1 |
| [E, p. 70](Manuscript.pdf#page=70) | [ArticleAfter.complete](Verification/Extensions/Interpreter/ArticleAfter.lean#L8) | Discharges this invariant for the specified file | C1, C2, A1 |
| [E, p. 71](Manuscript.pdf#page=71) | [ArticleInitialize.initializeTape](Verification/Extensions/Reader/ArticleInitialize.lean#L65) | Nonempty program, with arbitrary data | I1, C1, A1 |
| [E, p. 73](Manuscript.pdf#page=73) | [ArticleCycle.cycle](Verification/Extensions/Interpreter/ArticleCycle.lean#L38) | Present instruction gives a positive walk | C1, C2, A1 |
| [E, p. 76](Manuscript.pdf#page=76) | [ArticleFinish.finish](Verification/Extensions/Interpreter/ArticleFinish.lean#L29) | Absence yields the terminal representation | C1, C2, A1 |
| [E, p. 77](Manuscript.pdf#page=77) | [JointOutput.common](Verification/Extensions/Reader/ArticleCuts.lean#L112) | Includes a hypothesis on the completed progressive output | — |

The event lemma on p. 28 links the progressive output to physical dates between cuts. That link is proved in the paper. Neither agreement at completion nor the abstract cut structure proves the physical event lemma. The C.5 deduction for already disjoint publications concerns W and is also a paper corollary. For the scope of C.7, D and the experiments, see the [coverage table](FormalCoverage.md).

## Declaration index

Find a declaration by name, then return to the printed page or open its precise source.

- <a id="articleaftercomplete"></a>[ArticleAfter.complete](Verification/Extensions/Interpreter/ArticleAfter.lean#L8) · [E, p. 70](Manuscript.pdf#page=70)
- <a id="articleagreementcompleted"></a>[ArticleAgreement.completed](Additional/ArticleAgreement.lean#L14) · [Thm 7, p. 29](Manuscript.pdf#page=29)
- <a id="articlecentralmain"></a>[ArticleCentral.main](Verification/Extensions/Interpreter/ArticleCentral.lean#L13) · [Thm 1, p. 4](Manuscript.pdf#page=4)
- <a id="articleconversefamily"></a>[ArticleConverse.family](Verification/Extensions/Reader/ArticleConverse.lean#L20) · [Thm 1, converse, p. 4](Manuscript.pdf#page=4)
- <a id="articlecorebisect"></a>[ArticleCore.bisect](Verification/Extensions/Reader/ArticleCore.lean#L35) · [§7, p. 18](Manuscript.pdf#page=18)
- <a id="articlecoreimplemented"></a>[ArticleCore.implemented](Verification/Extensions/Reader/ArticleCore.lean#L71) · [§7, p. 18](Manuscript.pdf#page=18)
- <a id="articlecyclecycle"></a>[ArticleCycle.cycle](Verification/Extensions/Interpreter/ArticleCycle.lean#L38) · [E, p. 73](Manuscript.pdf#page=73)
- <a id="articledirectanswers"></a>[ArticleDirect.answers](Verification/Extensions/Reader/ArticleDirect.lean#L56) · [Thm 7, p. 29](Manuscript.pdf#page=29)
- <a id="articledirectconcrete"></a>[ArticleDirect.concrete](Verification/Extensions/Reader/ArticleDirect.lean#L87) · [§12, p. 32](Manuscript.pdf#page=32)
- <a id="articledirectreaders"></a>[ArticleDirect.readers](Verification/Extensions/Reader/ArticleDirect.lean#L20) · [Thm 7, p. 29](Manuscript.pdf#page=29)
- <a id="articlefinalafterload"></a>[ArticleFinal.AfterLoad](Verification/Extensions/Reader/ArticleFinal.lean#L14) · [E, p. 70](Manuscript.pdf#page=70)
- <a id="articlefinishfinish"></a>[ArticleFinish.finish](Verification/Extensions/Interpreter/ArticleFinish.lean#L29) · [E, p. 76](Manuscript.pdf#page=76)
- <a id="articlegraphworks"></a>[ArticleGraph.Works](Verification/Extensions/Reader/ArticleGraph.lean#L29) · [§7, p. 17](Manuscript.pdf#page=17)
- <a id="articlegraphgraphrule"></a>[ArticleGraph.graphRule](Verification/Extensions/Reader/ArticleGraph.lean#L48) · [§7, p. 18](Manuscript.pdf#page=18)
- <a id="articleinitializeinitializetape"></a>[ArticleInitialize.initializeTape](Verification/Extensions/Reader/ArticleInitialize.lean#L65) · [E, p. 71](Manuscript.pdf#page=71)
- <a id="articlemainlaw"></a>[ArticleMain.Law](Verification/Extensions/Reader/ArticleMain.lean#L45) · [Thm 1, p. 4](Manuscript.pdf#page=4)
- <a id="articlephysicalmachine"></a>[ArticlePhysical.machine](Verification/Extensions/Reader/ArticlePhysical.lean#L18) · [§7, p. 17](Manuscript.pdf#page=17)
- <a id="articlephysicalphysicalfile"></a>[ArticlePhysical.physicalFile](Verification/Extensions/Reader/ArticlePhysical.lean#L117) · [§7, p. 17](Manuscript.pdf#page=17)
- <a id="articlephysicalseedsize"></a>[ArticlePhysical.seedSize](Verification/Extensions/Reader/ArticlePhysical.lean#L122) · [Prop 6, p. 15](Manuscript.pdf#page=15)
- <a id="articlereaderstree"></a>[ArticleReaders.tree](Verification/Extensions/Reader/ArticleReaders.lean#L18) · [Prop 6, p. 15](Manuscript.pdf#page=15)
- <a id="articleshorteffective"></a>[ArticleShort.effective](Verification/Extensions/Interpreter/ArticleShort.lean#L23) · [§7, p. 18](Manuscript.pdf#page=18)
- <a id="articleshortmain"></a>[ArticleShort.main](Verification/Extensions/Interpreter/ArticleShort.lean#L27) · [§7, p. 18](Manuscript.pdf#page=18)
- <a id="articletargetgoal"></a>[ArticleTarget.Goal](Verification/Extensions/Interpreter/ArticleTarget.lean#L15) · [Thm 1, p. 4](Manuscript.pdf#page=4)
- <a id="articlewindowfullwriter"></a>[ArticleWindow.fullWriter](Verification/Extensions/Reader/ArticleWindow.lean#L59) · [Event lemma, p. 28](Manuscript.pdf#page=28)
- <a id="fixed50alltables"></a>[Fixed50.AllTables](Verification/Lean/F50Results.lean#L67) · [Thm 8, p. 30](Manuscript.pdf#page=30)
- <a id="fixed50answersat"></a>[Fixed50.AnswersAt](Verification/Lean/F50Results.lean#L23) · [Thm 1, p. 4](Manuscript.pdf#page=4)
- <a id="fixed50compactatdate"></a>[Fixed50.Compact.AtDate](Verification/Lean/F50Compact.lean#L51) · [§9, p. 23](Manuscript.pdf#page=23)
- <a id="fixed50compactchosen"></a>[Fixed50.Compact.Chosen](Verification/Lean/F50Compact.lean#L19) · [§9, p. 23](Manuscript.pdf#page=23)
- <a id="fixed50compactpoint"></a>[Fixed50.Compact.point](Verification/Lean/F50Compact.lean#L26) · [Cor 2, completed words, p. 4](Manuscript.pdf#page=4)
- <a id="fixed50cubecube_distance"></a>[Fixed50.Cube.cube_distance](Verification/Lean/F50Cube.lean#L174) · [C.5, p. 52](Manuscript.pdf#page=52)
- <a id="fixed50eightshowcase"></a>[Fixed50.Eight.showcase](Verification/Lean/F50Results.lean#L98) · [Cor 9, p. 31](Manuscript.pdf#page=31)
- <a id="fixed50frontierproofhypercubevia"></a>[Fixed50.FrontierProof.hypercubeVia](Verification/Lean/F50Lawful.lean#L829) · [C.5, p. 52](Manuscript.pdf#page=52)
- <a id="fixed50literalboundary"></a>[Fixed50.LiteralBoundary](Verification/Lean/F50Results.lean#L69) · [§9, p. 23](Manuscript.pdf#page=23)
- <a id="fixed50observablecomputes"></a>[Fixed50.Observable.Computes](Verification/Lean/F50Observable.lean#L50) · [§8, p. 19](Manuscript.pdf#page=19)
- <a id="fixed50physicalunionatomic_wvia"></a>[Fixed50.PhysicalUnion.atomic_WVia](Verification/Lean/F50Lawful.lean#L1393) · [C.4, p. 51](Manuscript.pdf#page=51)
- <a id="fixed50physicalunionunion_wvia"></a>[Fixed50.PhysicalUnion.union_WVia](Verification/Lean/F50Lawful.lean#L1367) · [C.4, p. 51](Manuscript.pdf#page=51)
- <a id="fixed50quadraticinvoiceusing"></a>[Fixed50.Quadratic.invoiceUsing](Verification/Lean/F50TimeLaws.lean#L258) · [Thm 14, p. 63](Manuscript.pdf#page=63)
- <a id="fixed50queriesexactwvia"></a>[Fixed50.Queries.exactWVia](Verification/Lean/F50Lawful.lean#L354) · [C.7, p. 56](Manuscript.pdf#page=56)
- <a id="fixed50queriesrecognized"></a>[Fixed50.Queries.recognized](Verification/Lean/F50Queries.lean#L77) · [Lemmas 10–13 (pp. 57, 58, 60, 61), p. 57](Manuscript.pdf#page=57)
- <a id="fixed50replaydirect"></a>[Fixed50.Replay.direct](Verification/Lean/F50Results.lean#L75) · [§12, p. 33](Manuscript.pdf#page=33)
- <a id="fixed50reserveslaws"></a>[Fixed50.Reserves.laws](Verification/Lean/F50StructuralBank.lean#L57) · [Lemma 3 (also pp. 8, 12), p. 6](Manuscript.pdf#page=6)
- <a id="fixed50sectionproofprefix_sectionvia"></a>[Fixed50.SectionProof.prefix_sectionVia](Verification/Lean/F50Lawful.lean#L2188) · [C.5, p. 53](Manuscript.pdf#page=53)
- <a id="fixed50sourcerestriction"></a>[Fixed50.SourceRestriction](Verification/Lean/F50Results.lean#L72) · [§10, p. 29](Manuscript.pdf#page=29)
- <a id="fixed50timescaleinputusing"></a>[Fixed50.TimeScale.inputUsing](Verification/Lean/F50TimeLaws.lean#L391) · [D.3, p. 67](Manuscript.pdf#page=67)
- <a id="fixed50universality"></a>[Fixed50.Universality](Verification/Lean/F50Results.lean#L29) · [Thm 1, p. 4](Manuscript.pdf#page=4)
- <a id="fixed50viewmaterialvia"></a>[Fixed50.View.materialVia](Verification/Lean/F50Lawful.lean#L121) · [C.3, p. 49](Manuscript.pdf#page=49)
- <a id="fixed50windowproofdirect"></a>[Fixed50.WindowProof.direct](Verification/Lean/F50Results.lean#L77) · [§9, p. 24](Manuscript.pdf#page=24)
- <a id="jointoutputcuts"></a>[JointOutput.Cuts](Verification/Extensions/Reader/ArticleCuts.lean#L86) · [Event lemma, p. 28](Manuscript.pdf#page=28)
- <a id="jointoutputbetween"></a>[JointOutput.between](Verification/Extensions/Reader/ArticleCuts.lean#L151) · [Event lemma, p. 28](Manuscript.pdf#page=28)
- <a id="jointoutputcommon"></a>[JointOutput.common](Verification/Extensions/Reader/ArticleCuts.lean#L112) · [E, p. 77](Manuscript.pdf#page=77)

## Rechecking an export

The [library revisions](Verification/Lean/versions.tsv) and the [base replay instructions](Verification/Lean/Replay.md) specify the environment. Build in order with the object directories on LEAN_PATH. In a clean copy of SCombinator run the block for one stream. To check a supplied export without rebuilding, start at the gzip command and omit the comparison with the regenerated file. Verify the SHA-256 against the [records](Certificates/Streams.json).

### O · F50Results

~~~sh
leanexport F50Results -- Fixed50.Universality Fixed50.AllTables Fixed50.LiteralBoundary Fixed50.SourceRestriction Fixed50.Replay.direct Fixed50.WindowProof.direct Fixed50.Eight.showcase > rebuilt.ndjson
gzip -dc Certificates/F50Results.ndjson.gz > proof.ndjson
shasum -a 256 proof.ndjson
cmp proof.ndjson rebuilt.ndjson
leanchecker --from-export proof.ndjson
nanoda_bin Verification/Lean/nano.json
~~~

### I · ArticleDirect

~~~sh
leanexport ArticleDirect -- ArticleDirect.concrete > rebuilt.ndjson
gzip -dc Certificates/ArticleDirect.ndjson.gz > ArticleDirect.ndjson
shasum -a 256 ArticleDirect.ndjson
cmp ArticleDirect.ndjson rebuilt.ndjson
leanchecker --from-export ArticleDirect.ndjson
nanoda_bin Verification/Extensions/Reader/Reader.json
~~~

### C · ArticleCentral

~~~sh
leanexport ArticleCentral -- ArticleCentral.main ArticleAfter.complete ArticleShort.effective > rebuilt.ndjson
gzip -dc Certificates/ArticleCentral.ndjson.gz > proof.ndjson
shasum -a 256 proof.ndjson
cmp proof.ndjson rebuilt.ndjson
leanchecker --from-export proof.ndjson
nanoda_bin Verification/Extensions/Interpreter/nano.json
~~~

### A · A corollary for every legal producer

After building C, keep the same object paths and compile the [corollary](Additional/ArticleAgreement.lean) separately. It combines the simulation of any legal producer with one invocation of the reading theorem at each input. A description need not be supplied by the compiler in C. The [check record](Additional/Checks.json) covers a separate export generated from this source.

~~~sh
lean -j1 -R Additional -o ArticleAgreement.olean Additional/ArticleAgreement.lean
export LEAN_PATH=".:$LEAN_PATH"
leanexport ArticleAgreement -- ArticleAgreement.completed > proof.ndjson
shasum -a 256 proof.ndjson
leanchecker --from-export proof.ndjson
nanoda_bin Verification/Extensions/Interpreter/nano.json
~~~

The three admitted axioms are propositional extensionality, quotient soundness and classical choice. An effective search supplies the computability conclusion even though the graph definition uses choice. A successful export check alone does not establish that the formal statement captures every assertion on the page.
