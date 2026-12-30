# Universal Computation by Head Reduction of the S Combinator Alone

**Tommy Goguely** · Independent Researcher, France

[Read the paper](Manuscript.pdf) · [Interactive Explorer](S-Combinator-Explorer.html) (download and open) · [Download the interactive notebook](Guided-Notebook.zip)

[Download the verification archive](S-Combinator-Verification.zip) · [Verify the formal proofs](FormalCoverage.md) · [Reproduce the experiments](Reproduction.md)

[Versions and scientific record](Revision.md) · [Citation](CITATION.cff) · [Tool versions](Verification/Lean/versions.tsv)

[Follow the paper through the sources](ReadingOrder.md) · [Declaration index and receipts](ProofRecords.md) · [Manifest](Manifest.sha256) · [Current project](https://github.com/vlcmstone/Publications/tree/main/SCombinator)

[Proof for the specified interpreter](Verification/Extensions/Interpreter/README.md) · [Intermediate proof](Verification/Extensions/Reader/README.md) · [Reader’s guide](Verification/ReadersGuide.md)

One finite tree, one rewrite rule and one bit per head contraction.

```text
S f g x  →  f x (g x)
```

The growth of the tree tells a fixed finite reader when to commit a result and what the result is. It receives only the parity of each increase in the number of S leaves. A separate structural reader can recover the same completed word directly from the tree. A provisional digit alone does not establish success.

## Reading paths

- **Five minutes.** Read the abstract and Theorem 1. In the Explorer compare a positive even increase with a zero increase. What information can a single parity bit convey?
- **Thirty minutes.** Follow the return in §§2–3, the interpreter in §7 and the event lemma in §9. Then compare a single step in §10 with independent steps in §11. The distinction between an available observation and a forced one matters throughout.
- **Detailed review.** Follow the [paper and source map](ReadingOrder.md) in either direction. Check the [scope of each proof](FormalCoverage.md) before interpreting a successful replay.

## Three ways to start

1. **Explore in a browser.** Choose the duplicated subtree. A positive even increase and a zero increase give the same bit. Compare the three scan tapes, jump to validation and step through the last observations. The [offline HTML](S-Combinator-Explorer.html) runs up to 65,536 exact steps per tape or compares the first 316,065 steps of all three tapes. Download the HTML file and open it locally. The optional Wolfram Cloud edition, when available, illustrates recorded examples only. [Sources and trace provenance](Explorer/README.md) are included.
2. **Experiment in Wolfram Language.** Extract the whole [guided notebook](Guided-Notebook.zip) into an empty folder. Follow [Start here](Notebook/START-HERE.md) to build a seed, execute actual S steps, inspect the parity sequence and compare the two orders of an independent pair. The notebook also runs the binary interpreter from §7 and inspects saved long runs.
3. **Check the evidence.** Read [the proof index](Verification/Claims.md) and [reproduction instructions](Reproduction.md). Extract the [verification archive](S-Combinator-Verification.zip) separately. With Python 3.10 or later and Node.js, run these short checks at its root.

```sh
python3 verify.py
python3 Checks/ProofMap.py
python3 Checks/Quick.py
```

## Evidence and scope

| Question | Where to look |
|---|---|
| What does Lean establish? | [Three proof streams and their scope](FormalCoverage.md) · [Central theorem](Verification/Extensions/Interpreter/ArticleCentral.lean) · [Statements](Verification/Lean/F50Results.lean) · [Receipts](Verification/Evidence/Seven.json) |
| What does the paper supply for the concrete interpreter? | [Audit boundary](Verification/FORMAL-SCOPE.md) · [Producer refinement](Verification/Extensions/Producer/Refinement.md) |
| How can I reproduce the experiments? | [Wolfram Language source](Verification/WolframLanguage/Fixed50.wl) · [Experiments and versions](Verification/S-Combinator-Reproduction.md) |
| How can I check the copies I obtained? | [Distribution hashes](Manifest.sha256) · [Archive contents](Verification/Manifest.sha256) |

The checked theorem fixes a single primitive recursive compiler for the specified 828-state file and proves that the structural answer and both validated parity readings (early and complete-cell) agree at the same validation time. The dates of progressive events rely on the paper proof and separate checks. Long literal reductions use smaller programs on the same controller. No complete S run of the 828-state interpreter is claimed.

Unrestricted reduction preserves a valid answer. Progress has explicit scheduling hypotheses. Arbitrary maximal waves can avoid progress. The paper separates those statements in §§10–11 and Appendix C.


## Independent access

The [guided notebook](Guided-Notebook.zip) contains the interactive examples and their local dependencies. The [verification archive](S-Combinator-Verification.zip) contains the notebook, proof sources and local checks. The [central proof stream](Certificates/ArticleCentral.ndjson.gz), [original proof stream](Certificates/F50Results.ndjson.gz) and [separate conditional theorem](Certificates/ArticleDirect.ndjson.gz) are separate downloads outside the archive. See the [reproduction guide](Reproduction.md) and [attribution notes](Attribution/README.md). All checks can be run locally. No public Wolfram Cloud deployment is required.
