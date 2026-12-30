# Sources and acknowledgements

The author's contributions and the use of AI are described in the paper. Its references identify the surrounding work. This directory does not confer any general licence for the original manuscript, data, notebook or programs.

The compressed certificate is a machine-readable export of proof terms and their transitive dependencies. It includes declarations from Lean and Mathlib. The original source trees and executables of the proof assistants are separate. See [the pinned versions and repositories](../Verification/Lean/versions.tsv) for dependency authors and revisions. The export changes the representation into Lean export JSON lines. The extra gzip layer preserves the stream exactly.

* [Lean](Lean.txt), [Mathlib](Mathlib.txt) and [the other Apache-licensed Lean dependencies](Dependencies.txt) supply their respective licence texts. The latter covers Batteries, Qq, Aesop, LeanSearchClient, importGraph, ProofWidgets and Plausible. The build also identifies [Cli](Cli.txt). A dependency in the build need not contribute any declaration to the final stream.
* The diagram scripts use ReportLab and DejaVu Sans from Matplotlib. The PDF contains embedded subsets. See [DejaVu notices](DejaVu.txt). Other typesetting resources come from TeX Live. No stand-alone font programs are supplied.
* The Wolfram Language files require a separately available compatible Wolfram installation. No Wolfram product, activation material, cloud account or service is bundled. The same separation applies to Python, the Python packages, Node.js, the C++ toolchain, Nanoda and the typesetting tools.
