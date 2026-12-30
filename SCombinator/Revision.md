# Versions and scientific record

## Identifying this work

This article and its supplementary materials form one project. Version **1.0.0** is identified by the project tag `s-combinator-v1.0.0`. Cite the tag or exact commit and the [SHA-256 manifest](Manifest.sha256) for the copy used. The article, the interactive page and the evidence can be checked offline.

| Component | Scientific content | Evidence |
|---|---|---|
| [Manuscript](Manuscript.pdf) | One head simulation, reflection of halting by a decreasing move budget, simultaneous validation of the structural answer and both parity readings (early and complete-cell) and an effective converse | Sections 7–10, [reader’s guide](Verification/ReadersGuide.md) |
| [Supplement](S-Combinator-Verification.zip) | Joint bound of 27 for the two new link charges and exact binary initialization count | Appendices D and E, [initialization proof](Verification/Extensions/Reader/ArticleInitialize.lean) |
| [Proof coverage](FormalCoverage.md) | The specified file with its compiler and post-loading proof, alongside the original and intermediate results | [Central statement and checks](Verification/Extensions/Interpreter/README.md) · [Original checks](Verification/Evidence/Seven.json) · [conditional checks](Verification/Extensions/Reader/ArticleDirect.json) |
| [Explorer](Explorer/README.md) | Exact short head evolutions, first unequal increments and parity observations, recorded terminal windows | [Local comparison](Explorer/Check.py) · [notebook](Guided-Notebook.zip) |

A [supplementary proof](Additional/ArticleAgreement.lean) derives completed agreement for arbitrary legal producer descriptions from the post-loading theorem and the common simulation. Its [separate checks](Additional/Checks.json) extend the supplementary materials without revising the manuscript or the three archived streams.

The component versions coincide at the initial baseline. The technical checks for this edition were reviewed on 30 December 2026. Individual records identify the scope of each check. A later proof applies to earlier material only where an explicit comparison establishes that relationship.

## How to cite and retrieve a version

The project page on `main` tracks current materials. For an exact version use the named tag or commit in the repository’s revision selector. Download the project at that revision, retain the manifest and verify the files before running them. For example, inside SCombinator run `shasum -a 256 -c Manifest.sha256`. Inside a separate extraction of the verification archive run `python3 verify.py`. The two manifests have different roots. For a result based on a later supplement, cite both the article version and the version that contains the evidence.

## Version policy

Only this project uses the prefix `s-combinator-v`. Tags identify complete snapshots. A published tag is never moved and its archives are never replaced. Corrections receive a new version and an entry here naming the affected claim, the reason and the evidence.

| Change | Example of a subsequent tag | Meaning |
|---|---|---|
| Patch | `s-combinator-v1.0.1` | Typography, exposition, technical repairs or reproducibility improvements without substantive scientific change |
| Minor | `s-combinator-v1.1.0` | Compatible new proofs, formal coverage, examples or additional results |
| Major | `s-combinator-v2.0.0` | Substantial change to the main theorem, its hypotheses, its scope or the construction |

Any change affecting validity is identified explicitly, whatever its version number. Each entry names the components that changed and the last checks for them. If only a certificate or the Explorer changes, retain the article version and report the unchanged PDF digest. A new snapshot of [formal coverage](FormalCoverage.md) must distinguish new conclusions from old ones and record which hypotheses were discharged. Older releases retain their original scope.
