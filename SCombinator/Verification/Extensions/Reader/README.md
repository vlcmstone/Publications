# A single simulation for the completed readers

> This note describes an earlier proof boundary. The completed-reading theorem for the specified file now discharges Works, Primrec and AfterLoad. See [the central statement and its limits](../Interpreter/README.md). References below to remaining premises concern the earlier results alone.

Keep the seven original roots and this new proof separate. Neither stream is a substitute for reading the statements and checking the hypotheses.

## The question settled by this proof

Fix the physical 828-state file, the tree builder and the readers. The parameter `a` translates a partial recursive code to a producer description, before the input is supplied. [ArticleDirect.concrete](ArticleDirect.lean) gives primitive recursive tree construction and the law in [ArticleMain](ArticleMain.lean) **conditional on** the following premises.

1. [ArticleGraph.Works](ArticleGraph.lean) requires legal descriptions and equality of their complete halting graphs with the indicated decoded functions. Agreement on terminating test cases would be insufficient.
2. `Primrec a` is an additional effectiveness hypothesis. The construction in §7 now gives this stronger property.
3. [ArticleFinal.AfterLoad](ArticleFinal.lean) requires a representation relation at the computed initial tape for every source program and input. Each enabled instruction must lift to a nonempty finite walk preserving the relation. Each absent instruction must lead to the required terminal tape. These unbounded obligations are still premises.

For the other direction, [ArticleConverse.family](ArticleConverse.lean) applies separately to either compact completed reader and any computable family of initial trees. The graph at the first commit is partial recursive. A finite path ending without a commit contributes no value. This converse requires no dispatch invariant. It asserts no agreement between the readers off the promised inputs.

## Why one simulation suffices

The relation supplied to the physical simulation already gives the raw literal of the output. A member yields a signal. Conversely, a claimed signal is reached by a free path, so its structural reading belongs to that same relation. Literal encoding is injective. The unique flat step determines the date and the filters agree at each date. This is a result about completed readings. The progressive observation of individual sends is a separate argument in Appendix E.

[ArticleInitialize.initializeTape](ArticleInitialize.lean) reaches the specified tape for a nonempty description of n bits and any m-bit input in exactly 120 n² + 416 n + 290 + 42 m² + (104 n + 248) m binary moves. This is a walk of that length. It does not by itself prove a first visit, continued simulation or absence of sends before that visit.

## Recheck

Start with the exact toolchain and imports of the adjoining Verification tree. The independent stream in Certificates has SHA-256 `a39f34a89415ea8e488eb1cf2d1c80bd0854f26d7337e97e2f742e223d1213e2` after decompression. It contains 9,400 declarations, including the quotient eliminator. The original seven-root export overlaps it. Never add their counts. See [measurements](ArticleDirect.json) for the two full checks and the separate replay on imports. Success on the stream certifies only dependencies actually used. In particular it does not certify every declaration in an imported source file.

From the project directory, extract to a fresh working directory with sufficient room. The configuration supplied for Nanoda must name the uncompressed stream. Keep the one-thread setting, the three permitted axioms and rejection of other axioms.

```sh
gzip -dc Certificates/ArticleDirect.ndjson.gz > ArticleDirect.ndjson
echo 'a39f34a89415ea8e488eb1cf2d1c80bd0854f26d7337e97e2f742e223d1213e2  ArticleDirect.ndjson' | shasum -a 256 -c -
leanchecker --from-export ArticleDirect.ndjson
nanoda_bin Verification/Extensions/Reader/Reader.json
```

For source elaboration, build the original imports in the supplied order, then use [ArticleOrder.tsv](ArticleOrder.tsv) in order in a working copy. It lists source digests and direct imports. Make the resulting object directories visible on LEAN_PATH alongside the pinned library directories. Compile one module at a time with `lean -j1 -o Name.olean Name.lean`. Export with `leanexport ArticleDirect -- ArticleDirect.concrete`. An elaboration with no output object does not satisfy the next import. Byte comparisons require identical tool versions and export settings. A fresh build of all Mathlib is a separate operation.
