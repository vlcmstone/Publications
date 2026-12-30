# One compiler for the specified table

[ArticleCentral.main](ArticleCentral.lean) fixes the same translation in the graph law, primitive recursion, the encoded tree and the reading theorem. Read [ArticleGraph](../Reader/ArticleGraph.lean), [ArticleMain](../Reader/ArticleMain.lean) and [ArticleFinal](../Reader/ArticleFinal.lean) for the actual quantifiers. [ArticleShort](ArticleShort.lean) supplies the compiler. [ArticleAfter](ArticleAfter.lean) combines the initial representation, [positive simulation](ArticleCycle.lean) and [closing computation](ArticleFinish.lean). The file is the machine defined in [ArticlePhysical](../Reader/ArticlePhysical.lean). No completed-reading conclusion requires a further hypothesis about the compiler or execution after loading.

## Checking the export

Use Lean 4.36.0 and Nanoda 0.4.17 (revision 4c544ed4099c8227f07d5de77ad1e69fb0740a27). From the SCombinator directory, start with an unused working directory. Allow space for the uncompressed stream and the checkers.

```sh
set -eu
mkdir central-check
cd central-check
gzip -dc ../Certificates/ArticleCentral.ndjson.gz > proof.ndjson
echo '603736159c132c3fc310855f40499f126573b76c871a57a900dd60b47522b2f1  proof.ndjson' | shasum -a 256 -c -
leanchecker --from-export proof.ndjson
nanoda_bin ../Verification/Extensions/Interpreter/nano.json
```

Compare the [kernel](centralKernel.txt) and [Nanoda](centralNanoda.txt) outputs. There are 14,123 declarations in 83,875,617 bytes. Only propext, Quot.sound and Classical.choice are admitted. The gzip SHA-256 is `44a3169b25a7ae76fbbcf82333dd4079cd1eacd83b3e9704419f59dad67b4bd2`.

## Reading and rebuilding

Use the [base order](../../Lean/Order.tsv) with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, then the [combined extension order](Order.tsv). Its 78 modules interleave 32 reader files and 46 further files. Paths start at Verification. Place the compiled modules on LEAN_PATH as explained in the [reader guide](../Reader/README.md). The recorded export requests `leanexport ArticleCentral -- ArticleCentral.main ArticleAfter.complete ArticleShort.effective`. Both auxiliary roots already belong to the transitive closure of ArticleCentral.main. From the extracted archive run `python3 Checks/ProofMap.py` to check the file hashes and direct import order before elaboration. A kernel read checks a proof stream. Rebuilding the sources and comparing the mathematical statements with the paper are separate tests.

This theorem concerns completed results. The stronger timing assertions about progressive sends, the full branching geometry and the asymptotic analysis have separate scopes.
