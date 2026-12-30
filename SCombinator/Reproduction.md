# Reproduce the checks

Use an empty working directory and an unmodified copy of [the archive](S-Combinator-Verification.zip). The adjacent [Verification](Verification/) directory exposes its contents for browsing. All commands below assume the top level of the extracted archive unless indicated otherwise. Keep Python assertions enabled.

## Short route

```sh
python3 verify.py
python3 Checks/ProofMap.py
python3 Checks/Quick.py
python3 Checks/Closing.py
node Extensions/Producer/Check.js
```

The first command checks the listed file digests and continuity of the two long native records. The next checks all 1,014 module hashes and direct import order. First check the archive digest in the separate project manifest, since an internal list alone cannot authenticate its own origin. The last checks the serialized file under the stated local read restrictions. For the pedagogical example and comparisons at dispatch cuts use the following separate commands.

```sh
python3 Checks/Dispatch.py
python3 Checks/ReadPaths.py
python3 Checks/PrefixReview.py
```

The two long scans count different populations. Dispatch includes bounded prefixes. ReadPaths exercises the restricted sites in 60 examples and an extra jump across absent records. The latter is a test of the case split. The unbounded argument is the phase induction in Appendix E. No finite timeout certifies divergence.

## Wolfram Language

Use Wolfram Language 15. Extract the full directory before opening the notebook. In a fresh kernel evaluate its two input cells in order. The raw answer and the literal output have different types. In the scan examples the single raw bit is too short to contain a literal digit.

```sh
cd WolframLanguage
wolframscript -local -file Smoke.wls
```

The notebook uses bounded prefixes, small occurrence examples, and recorded observations. Full replays are separate computations. See [the reproduction guide](Verification/S-Combinator-Reproduction.md) for the distinction between Node, C++ and native Wolfram results.

The [guided bundle](Guided-Notebook.zip) is a stand-alone alternative. Extract it into an empty directory, open the notebook there and evaluate the first two input cells in order. The extra panel traces the interpreter in binary moves, tests events on saved parity windows and compares both orders in an occurrence square. In the root of this extraction, `wolframscript -local -file Check.wls` tests the underlying functions without a graphical front end. Long records are read from files. The bundle does not re-execute billions of steps on opening.

## Formal route and typesetting

To replay [the recorded stream](Certificates/F50Results.ndjson.gz), start in a clean working copy of the complete SCombinator directory. Check both layers.

```sh
shasum -a 256 -c Manifest.sha256
gzip -dc Certificates/F50Results.ndjson.gz > F50Results.ndjson
echo 'ab4368b2d20b47b9665577f4946beaa1fe5cd95c77b8961a96a94d3b74473e3d  F50Results.ndjson' | shasum -a 256 -c -
```

The decompressed file occupies 123,376,593 bytes. Run the checkers in a directory containing this file and a copy of the supplied Nanoda configuration with the export path pointing at it.


[Lean versions](Verification/Lean/versions.tsv) pin the external dependencies. [Build order](Verification/Lean/Order.tsv) covers 936 source modules. Run the separate [proof instructions](Verification/Lean/Replay.md) in a prepared Lean 4.36.0 environment. Check [nano.json](Verification/Lean/nano.json) before starting Nanoda.

For a full finite audit use `python3 Checks/Review.py`. For two isolated typesettings, regenerated figures and page rendering use `python3 Checks/Qualify.py ../new-report` with an unused output path. See the [version and tool list](Verification/S-Combinator-Reproduction.md). Compare the page renderings as well as file hashes. PDF bytes can depend on the exact TeX, fonts and graphics libraries.

## Attribution

The manuscript identifies the author, related work and AI contributions. Lean, Mathlib, Nanoda, Wolfram Language, Node.js, Python, TeX and the graphics tools are separate dependencies subject to their own terms. Their installed environments and proprietary runtimes are outside the distribution. No general reuse licence for the original manuscript or code is granted here.


## Additional checks for this revision

From the project directory containing Certificates and Verification, start with the [specified interpreter](Verification/Extensions/Interpreter/README.md) for the unconditional functional theorem. Use [the conditional proof guide](Verification/Extensions/Reader/README.md) for the separately checked stream and its explicit hypotheses. The [prefix comparison](Explorer/README.md) has a light mode and a full integer check. The original source-order file still describes the seven-root export.
