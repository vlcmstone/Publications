# From the paper to the proofs

Start with the [paper](Manuscript.pdf) and [coverage statement](FormalCoverage.md). The [proof index](Verification/Claims.md) lists the original roots and their dependencies. The [reader extension](Verification/Extensions/Reader/README.md) has its own assumptions. Source names below identify points of entry. A file in a row does not imply formal coverage of that entire section.

| Pages | Question | Start here |
|---|---|---|
| 2–5 · §1 | What is fixed before the choice of function? | [Original statements](Verification/Lean/F50Results.lean), then [the law for a specified table](Verification/Extensions/Reader/ArticleMain.lean) |
| 5–14 · §§2–4 | How does a duplicated argument support a return and a memory edit? | [Derivations and reading guide](Verification/ReadersGuide.md), [trial](Verification/Lean/F50Trial.lean) |
| 14–17 · §§5–6 | Which part depends on the input? | [Physical representation](Verification/Extensions/Reader/ArticlePhysical.lean), [transfer](Verification/Extensions/Reader/ArticleTransfer.lean) |
| 17–19 · §7 | How are source instructions and outputs related? | [Compiler](Verification/Extensions/Interpreter/ArticleShort.lean), [producer](Verification/Extensions/Reader/ArticleProducer.lean), [graph](Verification/Extensions/Reader/ArticleGraph.lean), [converse](Verification/Extensions/Reader/ArticleConverse.lean) |
| 19–29 · §§8–9 | When may the result be accepted? | [Readers](Verification/Extensions/Reader/ArticleReaders.lean), [pulse](Verification/Extensions/Reader/ArticlePulse.lean), [window](Verification/Extensions/Reader/ArticleWindow.lean) |
| 29–32 · §§10–11 | What survives internal steps and branching? | [Source restrictions and all tables](Verification/Claims.md), [union](Verification/Lean/F50Union.lean) |
| 32–35 · §12 | Which statements are conditional? | [Core](Verification/Extensions/Reader/ArticleCore.lean), [central theorem](Verification/Extensions/Interpreter/ArticleCentral.lean), [intermediate theorem](Verification/Extensions/Reader/ArticleDirect.lean), [experiments](Reproduction.md) |
| 36–38 · §13 | Which input convention and reduction order are used? | Read the suffix construction in the paper and the [attribution record](Attribution/README.md) |
| 38–46 · A–B | What representation and domain do the bounds assume? | Compare the paper with [formal scope](Verification/FORMAL-SCOPE.md) |
| 46–63 · C | What is exposed in one step? | [Coherent families](Verification/Lean/F50Coherent.lean), [hypercubes](Verification/Lean/F50Hypercube.lean). For the paper corollary on a disjoint family, see C.5, pp. 52–53. Read C.7 first at radius 25. |
| 63–70 · D | Which costs survive a failed trial? | [Visits](Verification/Lean/F50Visits.lean), [tree visits](Verification/Lean/F50VisitsTree.lean). Separate tree size and shared storage. |
| 70–77 · E | What does a dispatch require? | [Loading](Verification/Extensions/Reader/ArticleLoading.lean), [cuts](Verification/Extensions/Reader/ArticleCuts.lean), [closure](Verification/Extensions/Interpreter/ArticleAfter.lean), [statement](Verification/Extensions/Reader/ArticleFinal.lean), [scan](Verification/Extensions/Producer/Scan.txt) |

## From a declaration back to the paper

The [page index](ProofRecords.md#page-index) links the printed results to individual lines. The [alphabetical index](ProofRecords.md#declaration-index) leads back from each declaration to the paper.

| Source entry | Return to | What to check |
|---|---|---|
| [ArticleCentral.main](Verification/Extensions/Interpreter/ArticleCentral.lean#L13) and [ArticleMain.Law](Verification/Extensions/Reader/ArticleMain.lean#L45) | §1, §7 and §12 | Read the law with its specified table and compiler. Distinguish the result at completion from the times of individual emissions. |
| [ArticleShort.effective](Verification/Extensions/Interpreter/ArticleShort.lean#L23) | §7 | Check effectiveness of the compiler separately from correctness after loading. |
| [ArticleFinal.AfterLoad](Verification/Extensions/Reader/ArticleFinal.lean#L14) and [ArticleAfter.complete](Verification/Extensions/Interpreter/ArticleAfter.lean#L8) | §7 and Appendix E | Compare the premise with its discharge. For the timing of each new output bit read the event lemma on p. 28 and the window argument in E. |
| [Universality](Verification/Lean/F50Results.lean#L29) and [LiteralBoundary](Verification/Lean/F50Results.lean#L69) | §§1, 8–9 | Compare the original input and boundary conditions with those for the specified interpreter. |
| [AllTables](Verification/Lean/F50Results.lean#L67) | §§10–11 and Appendix C | Check the hypotheses on observations before using a union or distance law. For the disjoint-family corollary read C.5. |
| [Quadratic.invoiceUsing](Verification/Lean/F50TimeLaws.lean#L258) | Appendix D | Identify the journey and its parameters before applying the cost table on p. 70. |

Read [the combined proof](Verification/Extensions/Interpreter/README.md) for the three discharged premises of ArticleDirect.concrete and the [dependency order](Verification/Extensions/Interpreter/Order.tsv). Use [formal coverage](FormalCoverage.md) to distinguish the three proof streams and the claims proved on paper.
