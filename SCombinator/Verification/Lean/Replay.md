# Verification stream

Run from Lean after the build with this directory first in LEAN_PATH. Keep stdout separate from diagnostics. Use the versions in the reproduction guide.

```sh
set -eu
leanexport F50Results -- Fixed50.Universality Fixed50.AllTables Fixed50.LiteralBoundary Fixed50.SourceRestriction Fixed50.Replay.direct Fixed50.WindowProof.direct Fixed50.Eight.showcase > proof.ndjson
wc -c proof.ndjson
shasum -a 256 proof.ndjson
leanchecker --from-export proof.ndjson
nanoda_bin nano.json
```

Compare with 123376593 bytes and ab4368b2d20b47b9665577f4946beaa1fe5cd95c77b8961a96a94d3b74473e3d. Byte identity also depends on the exporter's traversal order and environment. Investigate any difference before using the historical receipts. For a second generation change only the output filename and compare with cmp. The configuration rejects unlisted axioms. The verification archive includes the sources and evidence. The compressed export is a separate file, `Certificates/F50Results.ndjson.gz`, in the full project. Obtain the pinned external libraries separately.
