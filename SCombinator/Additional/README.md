# Additional checks outside the original export

## Terminal conversion

`lean -j1 ArticleClosing.lean` checks the sum of the component costs in Appendix D, the transfer identity with a decreasing unconverted suffix, and reconstruction of the entire word, including zeros. The file imports only Std. The adjacent JSON records the command’s source and object digests and reported axioms. The tape implementation of the components is a separate argument in Appendix E. No Nanoda receipt for this file is implied.

## Independently decode the concrete binary file

In this directory with Python 3.12 and the adjacent Verification tree, run in a working copy.

```sh
mkdir regenerated
python3 -B -c "from pathlib import Path as P; import finite; finite.emit(P('../Verification'),P('regenerated'))"
cmp Finite.json regenerated/counts.json
```

The check decodes the twin records and reconstructs the original bit string, tests label reachability in the finite scan graph and walks each edge for the required bits. The generated Lean file can be compared byte for byte with the supplied ArticleTable.lean. The count of 246 includes only intermediate reads. In the two origin rows the zero residue is represented by 8. A visit at distance zero would count the departing cell again, adding four spurious cases. A finite edge test alone says nothing about reachability of illegal input tapes.

## Kernel-checked finite path conditions

```sh
cmp regenerated/ArticleTable.lean ArticleTable.lean
lean -j1 ArticleTable.lean
lean -j1 ArticleCuts.lean
```

The corrected generator uses the identifier slotMatches to avoid a reserved Lean keyword. ArticleTable.conforms checks the 558 displacements and the two terminal absences using the kernel. A packed natural number encodes 32 consecutive slots. A set mask bit excludes the intermediate read of one. A clear bit requires both readings, unchanged symbols and a common target. The two distinguished states cannot be intermediate states. The path predicate is conditional on the specified reads. Recovering the bytes and named paths from the original files is the separate, reproducible comparison above. The universal phase argument establishing the reads on reachable configurations is in Appendix E.

## Composition

ArticleCuts proves finite and infinite cut lemmas, including preservation of the set of output prefixes, transfer of productivity and control between successive cuts under its explicit hypotheses. It is not a construction of the cuts of the concrete machine.

ArticleTransfer requires the external dependencies and 936 compiled modules in the verification guide, with F50Results on the Lean search path. Run `lean -j1 ArticleTransfer.lean` separately. The file includes the conditional adapter and additional results for the same table and tree. The premises Wraps and Realizes are visible in Fixed50.Single.conditional. Compiling that theorem leaves those premises as obligations for the application. Do not import a second copy of the adapter from the archive into the same environment.

For these four modules the adjacent JSON files record the source and object digests and the axioms reported by Lean 4.36.0. None of these four new modules belongs to the historical export.

## All legal producer descriptions

[ArticleAgreement.completed](ArticleAgreement.lean) specializes the common simulation to each legal description, using the concrete post-loading theorem. The structural answer and both filters are compared at commitment and on the same recorded prefixes. This statement does not supply the segment hypotheses of ArticleCuts. See the [separate export checks](Checks.json) and [rebuilding instructions](../ProofRecords.md). Use only the copies of ArticleCuts, ArticleTable and ArticleTransfer in the combined extension order when building its dependencies.
