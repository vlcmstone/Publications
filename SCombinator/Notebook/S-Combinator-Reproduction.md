# Using this guide with the notebook

Only the examples and their local dependencies are in this archive. The technical paths and commands below refer to the root of the separately extracted S-Combinator-Verification.zip. For the local notebook use START-HERE.md.

# Verification levels

Start at the extracted root. Python 3.12 and Node.js 24 are the reference versions. No network access is needed for finite checks after tools are installed.

1. python3 Checks/Quick.py checks the manifest, dependency tables, return paths, recorded windows and finite interpreter map. Exit 2 indicates missing runtime, 1 a failed check. An omitted suite has no pass status.
2. python3 Checks/Review.py also runs writer masks, the controller tests, the binary experiments and a long alarm witness. Allow time for the large symbolic and literal loops. The independent Cuts.js checks 420 snapshots on 36 binary runs (12,755,118 moves). Optimal.js checks the two candidate counts 42,889 and 44,638, and all admissible pairs by a covering pivot. It stores 94 histories of 56,534 bytes each plus the reducer.
3. node Checks/Collision.js is optional and substantial. It takes 323,156,619 head steps, retaining the active arguments and dropping only old trailing operands. It fails on underflow and compares both entire buffers to Evidence/Windows. The C++ replay below provides a different implementation.
4. The proof export, full native replays and typesetting are separate. The seven-root export is not bundled. Distribute the verified compressed stream separately with a digest of its decompressed bytes, tool versions and the two verifier receipts. See Lean/Replay.md.
5. The vector time diagram is native TeX in Figures/Observations.tex. To qualify, unpack into two clean directories and regenerate figures and the PDF independently in each. Fix SOURCE_DATE_EPOCH, TZ=UTC and the same TeX distribution. Compare PDFs with cmp. Check log diagnostics, PDF destinations, embedded fonts (pdffonts), extracted text (pdftotext -layout) and each rendered page. A binary mismatch requires investigation of metadata and rendered content before signing off.

# Reproducing the results

Use a fresh extracted copy and keep the original immutable. Only the manuscript is needed to read the argument. All scripts here are local. Do not use Python optimization flags. Start with python3 verify.py in the extracted directory. Verify Manifest.sha256 before generating additional files.

## Finite checks

With Node.js 24 run node Checks/Identities.js and node Checks/Columns.js. The second program independently marks each spine offset in the two long elementary calls. Expect offsets 0 through 4 and 11 for B, 0 through 4 and 10 for G. The strip counts are 10 and 11. The projection proof in C.7 explains why this finite calculation covers arbitrary developments. The program regenerates the open reductions, compares all parity edges with Checks/Arcs.json, checks root marks and the constraints on discarded fields, and tests both pattern masks and the nine structural classes. Counts are 46 templates, 540 steps, 251 detached fields, 321 entries, 271 distinct edges. These computations use symbolic trees, not samples of legal input trajectories. Their interpretation requires the substitution and simulation arguments in the paper.

Run node Checks/Controller.js for a separate list-level comparison. It prints the two successful tag sequences and a bounded prefix result for 100. There are 491 halts and 1084 inconclusive prefixes in the one-state test with twenty dispatches. A prefix cannot establish divergence. The paper proofs in Appendix D are outside the seven-root export.

## Figures and typesetting

Run python3 Figures/generate.py with Python 3.12, ReportLab 4.4.9 and matplotlib 3.10.3. The program checks the first 13 increments by direct substitution, 80 sample positions per input and the first 128 outgoing increments of the common terminal. Run python3 Figures/generate_memory.py with Node.js available for the independent vector plate. Figures/Memory.pdf, Figures/Square.pdf and Figures/Growth.pdf are the vector plates used by the paper. The SVG views illustrate the same data. The generator needs only the supplied JSON data. With TeX Live, Latin Modern and the packages listed in the preamble, run pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Manuscript.tex three times. References are integral to the source. Keep all five appendix files together.

## Wolfram Language

Use a fresh Wolfram 15 session. From the package root run wolframscript -file WolframLanguage/Smoke.wls. Evaluate the two cells in S-Combinator-Demonstration.nb in order. The tiny trees use 0 for S. The compiled example uses an immutable shared representation. An occurrence is still a path in the unfolded tree. The live limit is 256 steps. A correct 16-step scan has 13,650,366 leaves and trace 1100001001100011. Neither reader has validated. Supplying the bits to the separate parity tab does not supply the seed. Compare a miniature commute in the final tab. Labels in the records tab come from stored experiments.

The compiler and readers are in WolframLanguage/Fixed50.wl. The file and namespace retain their technical identifiers for compatibility. To examine a bounded segment of the optimized implementation in isolation, copy Fixed50.wl and Thin.wls into an empty working directory. Write {"name":"110","offset":0,"span":1,"test":false,"cross":false} to vm.json. Only under local resource supervision, run WolframKernel -noinit -noprompt -script Thin.wls there. This is already 1,048,576 contractions. Inspect new.bin and vmreply.json. The long experiments used several historical versions and independent checkpoint controls. This diagnostic does not recreate the full campaign. Never provide untrusted binary checkpoints. The primary evidence is the archived observations, not the user interface. A running checksum is not a mass.

## Formal verification

Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib revision fc4f59e5 and lean4export 3.1.0. Lean/Order.tsv gives the source hashes and import order. In the corresponding preinstalled Lean environment put Lean on LEAN_PATH, with Mathlib, its dependencies and the compiled external imports available. Run python3 Lean/build.py only when a full local source rebuild is wanted. Check the printed axioms against Evidence/Seven.json. The declarations in F50Results.lean provide the public theorem statements. Evidence/Dependencies.tsv distinguishes direct and transitive dependencies by recording edges. The seven root names and their dependency counts are in Claims.md.

With the matching exporter and the compiled modules, use the commands in Lean/Replay.md. The distribution pins nanoda_lib 0.4.17 at 4c544ed4099c8227f07d5de77ad1e69fb0740a27. The recorded ARM64 executable has SHA-256 85daddc584afe0d8fa28e18d4c566219bc3c8ddd8b0d43b90285a8f5b35faf2c. A different build need not give an identical executable. Evidence/Seven.json is an extract of the receipts. No claim is made of a clean rebuild of all Mathlib imports, or of formal refinement of the Wolfram programs. The common export is a separate large artifact.

## Additional checks for Appendix C

Run node Checks/Seams.js in a trusted, manifest-verified copy. It evaluates the equations function in Identities.js and redoes each reduction with a separate occurrence marking. It also compares the completed phase with a direct head step on all 2,056 ordered shapes with at most nine leaves at levels 1 through 3. This small regression test does not replace the proof by induction. The 25-step argument in C.7 is a paper consequence. The seven-root receipts apply to the formal 19-step construction.

## Checking the worked write and typesetting

Run node Checks/Packets.js in the extracted directory. The controller rows are read from the manuscript. The rank-zero packet uses seven list steps. The access check uses 150, the edit of the old spare 86 and its pop example 66. These counts are not head-step indices.

Regenerate the memory plate with python3 Figures/generate_memory.py and the remaining plates with python3 Figures/generate.py. Run pdflatex -no-shell-escape -halt-on-error Manuscript.tex three times. The numbered results use cross-references. Check the final log and table breaks.

The notebook and panel label the scan records as raw. The reduction engine is unchanged. The example is a list calculation, separate from the native engine. Both 110 and 111 have complete native records. Neither not0 nor not1 has a complete native record here. The 64-bit strips of Figure 3 do not encode the earlier output on their own.

Run `node Checks/Readers.js` at the archive root (Node 22 or later). Compare its JSON with Evidence/Readers.json. The script reads the literal SmallTableS in WolframLanguage/Fixed50.wl and the walk graph, without invoking a Wolfram kernel. Pattern detection, the two filters and partition refinement are implemented independently in JavaScript. The named native records are checkpoint evidence, not saved trees at every step. See Claims.md for the scope of the common export.

Run `node Checks/ReplayPairs.js` to compare word, validation index and recorded endpoint on all five completed pairs. For 110 and 111 it also walks the segment chains and compares the state index, growth and depth with the embedded Node samples. This checks stored observations, without rerunning the computations.

For the 79-step detour, Checks/Readers.js tests the recorded deltas for id and 100, the two readers, and the 49 path hints after the head prefix. Each trace row lists one-based bit index, probe class (2 short or 3 long), pattern output and table output (0 silent, 1 or 2 data, 3 commit). The pattern scanner sees one short probe at 40. Only the table commits at 79. This check uses stored increments. For the physical occurrence test the Wolfram 15 command from the extracted root is `wolframscript -file WolframLanguage/Detour.wls`. Its evidence path has been adjusted to this layout. Evidence/NativeDetour.json records the original run. The two examples do not test all schedules.

Run `node Checks/Terminal.js` from the extracted root. It tests the paper calculations separately from the proof export. To check the filter by hand, discard 26 bits and emit the fourth bit of each subsequent complete 13-bit cell. On raw 0 and raw 1 the result is empty. With a 26-bit header and one complete cell whose fourth bit is zero, the emitted word is 0 at length 39. A pending observation remains undefined until commitment. Scan is a specialized table. The timing records refer to raw output.


Run `node Checks/Marker26.js` from this root. An exhaustive search in the product with the graph in Checks/Arcs.json must give 58 reachable pairs, zero premature matches and 16 successful boundary checks across four short-probe words. A separate longest-suffix search checks exclusion again. No full simulation is required.

## Checking the length and delay bounds

Run these commands from the extracted directory with Node 24 and no network access.

    node Checks/Identities.js
    node Checks/Minimum.js
    node Checks/Frontier.js
    node Checks/Terminal.js

Identities recomputes 321 labelled entries including repetitions (271 distinct). Minimum adapts the independent forward enumeration of the reserved-word problem. It deletes short edges for the lower bound. Frontier uses a separate reverse traversal on the full graph for deadlines and repeats the reduced-graph test. It prints a JSON object equal to Evidence/Frontier.json after parsing. The four final labels are in decreasing lexicographic order. Entry cur is the first absent suffix length at that instant within the examined label and terminal prefix. Entry best is the minimum through that instant. Null indicates no such suffix. The unused row 4 of delta is null. The four fast words have lengths 47, 52, 57, 57. At delay 27 one word suffices. These programs check finite graph properties. The proof of graph inclusion and the infinite-tail argument are in the paper. Terminal checks the component sums of all 1,000 blocks independently of the observer tables.

## Physical factors

Checks/Builder.js implements the same controller with a command inventory. The rows are read from WolframLanguage/Fixed50.wl. Checks/Physical.js uses opaque arguments to generate the parity refinement and checks the product by two suffix algorithms. Run `node Checks/Physical.js`. Expect 616 distinct edges and 207 pairs with 1,270 traversals for the eleven-bit test.

Run `node Checks/Witness.js` separately. It performs 129,304,259 head contractions of the one-state halt file on tape 1 and stops before the flat step. The stack discards only old trailing operands and aborts on underflow. The prefix thus follows the same steps by the suffix law. Expect 1,197 distinct eleven-bit windows before the cut and 31 candidates ending after it. The script checks the exact pre-cut end dates of 30 candidates against Evidence/WindowPositions.json, and the ten-bit prefix at 57,777. Dates count consumed bits. These positive occurrences give the lower bound. The upper bound requires the refined graph. This is separate from the paired Wolfram and Node runs.

The time of the first matching factor is counted at its last letter. The synchronized reader commits at the cut. In contrast, the family of four crossing words reports two steps later, the eleven-bit test twelve steps later, and the 26-bit test 27 steps later. Only the first reader returns the word.


For the sharp delay corollary use the same single Witness.js run. The stack guard must remain enabled. The last retained arguments in storage order are the next ones to be consumed. Appendix B proves that trimming a trailing suffix in order of use preserves this checked prefix. Physical.js tests exclusion in the refined graph independently of the finite witness. Neither program derives graph membership from the S rule.

## Complete nonempty answers in section 12

Do different reading origins give different **filtered** answers on actual parity streams? Check the small source executions and the recorded summaries with `python3 Checks/CheckNonempty.py`. The inputs in Checks/Nonempty.json list the tape z and transitions by state, scanned symbol and branch, in Builder.js order [next state, written symbol, direction]. Null is halt. The horizons are predictions fixed before the runs. Evidence/Nonempty.txt contains the observed summaries. These checks are independent of the two historical Wolfram/Node examples.

For an optional full replay use a 64-bit POSIX environment with Node 24, a C++17 compiler (tested with GCC 14.2), and at least 10 GB of free writable local scratch space in the working directory. Work in a fresh copy. The scratch file is immediately unlinked. Run one case at a time. Avoid memory-backed working directories. A storage failure invalidates the run.

```sh
set -eu
g++ -std=c++17 -O3 Checks/Nonempty.cpp -o replay
for name in read0 read1 move0 move1
do
  node Checks/Nonempty.js "$name" > seed.txt
  ./replay < seed.txt
done > observed.txt
diff -u Evidence/Nonempty.txt observed.txt
```

The driver generates the closed seed with Builder.js and the controller stored in Fixed50.wl. The C++ loop descends the left spine, removes f, g, x and continues at f with x and (g x) ahead of the old remaining arguments. Nodes carry leaf parity by XOR. Each step feeds 1 XOR parity(x) to the raw reader until commit. The step is flat precisely when x is the single leaf. After commit the recorded raw word is filtered at complete 13-letter boundaries following the initial 26 letters. The alarm consumes all bits independently. A missing operand, a second flat step or alarm, or a mismatch terminates the check with failure. No timing prediction selects a redex or emits a bit.

As in Appendix B, when the residual stack exceeds 220 arguments only the next 75 are retained. The induction identifying the retained prefix applies until a possible underflow, checked on every step. Static nodes persist. Temporary nodes use reference counting. The two read traces used the same transition loop with a deque or a file-backed arena, the two move traces use the file-backed arena. The summaries describe finite observations only. They are not structural-reader executions or proofs of software refinement.


## Progressive and scheduling checks

From the fresh extracted root, run node Checks/Decision.js, node Checks/Progressive.js and node Checks/Reserve.js. Expect two complementary endings, successful checks at all four short-probe joins, 94 successful comparisons with minimum 56534, and three inspected sites on each of four example seeds (the root and two terminal subtrees). These last examples check addresses only. The proof for all reachable terms is in C.3. Run node Extensions/Progressive/Writers.js and compare the parsed JSON to Extensions/Progressive/Writers.json. The 21-position test uses the symmetric rule of E.

Only if resources permit, node Extensions/Progressive/Traces.js . both regenerates the long prediction using identities. Other names are repeat, quiet, read0 and alternate. Each case checks its record. The inherited records used the earlier event rule. The supplied version tests the symmetric rule at the same decisions. The long expansion is optional and is not an elementary replay.

Use Lean 4.36 with Std in separate scratch directories. In Extensions/Progress, set LEAN_PATH to the current directory and compile in order Robust, Activation, Rounds, Reserve, Schedules, Contracts with lean -o Name.olean Name.lean. In Extensions/Progressive check Stream.lean and Frontier.lean separately. Preserve logs, check axiom listings and require the runtime projection comparison to pass. Supplied logs are historical records only where available. Do not mix these modules into Lean/Order.tsv. The extra modules are not prerequisites for the original export.

## Local events in literal head traces

Run `python Checks/CheckWindows.py` from the package root. The ten archived windows cover all event endpoints and the final endpoints of five runs. This check also verifies four collisions after deletion of individual remote positions on the tabulated writer domain. Those are not lower bounds over all readers.

In a fresh Wolfram kernel load WolframLanguage/Panel.wl and evaluate ProgressiveCheckS[demoRoot] (expected True), then panel[]. The Progressive tab evaluates the rule on stored parity data, without simulating the long run. ProgressiveEventS takes a chronological binary list. Waiting indicates an incomplete window. Silent refers to its final step only. Event times count increments starting at one. The flat line in a receipt gives the index of the contraction, one more than the validation date. The new interface awaits native kernel and front-end qualification.

For full regeneration on a 64-bit POSIX system with ample memory and disk, run the following Bash commands in a clean extraction. Each job retains the full spine, uses a temporary sparse arena of up to 9.6 GB and can consume several GB of RAM. Run one job at a time. The arena limit is a hard stop. Do not run these commands on a memory-constrained computer.

```bash
set -eo pipefail
mkdir physical
g++ -O3 -std=c++17 Checks/StreamReplay.cpp -o physical/run
for pair in 'halt 65342898' 'left 180000000' 'silent 180000000' 'zero 180000000' 'repeat 351000000'
do
  set -- $pair
  node Checks/StreamSeed.js "$1" | (cd physical && ./run "$2") > "physical/Stream-$1.txt"
  cmp "physical/Stream-$1.txt" "Evidence/Stream-$1.txt"
done
for f in Evidence/Windows/*.txt
do
  cmp "$f" "physical/${f##*/}"
done
```

The halt file has no move. The other four traces use one state, a move on zero and no move on one. On empty input, repeat writes one and moves right, zero writes zero and moves right, and left writes zero and moves left. Silent uses the same left-moving file on one explicit zero. These examples test the observation mechanism of Appendix E independently of the full producer interpreter. Receipts omit the intervening parity stream. Recompute the full trajectories to check that no events were skipped.

## Common program for final and progressive output

From the extracted root run python3 Checks/Review.py with assertions enabled, Python 3.12 and current Node. For the interpreter alone run node Extensions/Producer/Check.js, node Extensions/Producer/Test.js and python3 Extensions/Producer/Full.py. Compare parsed JSON of the latter two with Tests.json and Full.json respectively. Expect 349 labels, 558 paths and 60 complete runs totalling 35,810,404 moves. See Refinement.md in Extensions/Producer for the legal domain. The four bounded prefixes test observations only. The 188 finite return calculations use Extensions/Common/Join.js. Other earlier executable material under Extensions/Common concerns a historical witness. Do not mix its counts with these tests. No complete S replay of the interpreter is claimed.

## Independent cross-checks from the archive root

Run python3 Checks/Ancestry.py to trace the two return addresses backwards. Compare its heights with the two digit strings in C.7. L means 0, R means 1. This check is independent of the forward marks in Columns.js. The finite computations do not prove the transport lemma.

Run python3 Checks/ProofIndex.py . to rebuild the seven dependency closures from the supplied edges and check the two tables in Claims.md. Expect 34 and 25 indexed entries. This checks links into the recorded export, not semantic equivalence with the English proofs. FORMAL-SCOPE.md specifies the remaining proof obligations. Run python3 Checks/Review.py for the combined checks in a fresh extracted directory.

## Additional cross-checks

Run node Extensions/Producer/Guards.js and compare parsed JSON with Guards.json in that folder. Checks/Review.py includes this comparison. The field table is in Appendix E. Checks/Identities.js checks all six groups in the inventory of open calculations.

For a fresh build run python3 Checks/Qualify.py ../qualification in the extracted root. The destination must be new. This additional driver requires the Review dependencies, pdfLaTeX, Poppler, ReportLab and matplotlib. It records versions, runs Review once, restores a second copy from the manifest, generates the figures and runs three TeX passes per copy. It compares PDFs, checks logs, fonts and extracted text, then renders each page. A missing checks.json is not a pass. Inspect every image and any remaining warnings. The driver itself awaits native qualification. It runs neither Lean nor Wolfram.

## Isolating terminal conversion

Run `python3 Checks/Closing.py` from the extracted root. It decodes the supplied table and enters at erase1 from Map.json. It tests all words up to eight bits and three patterns at each of lengths 16, 32, 64, 128 and 256. The work cells are filled with ones subject to the journal marks, origin and zero neighbour. The checks cover the frame, separator, final head distance, stopping instruction and exact cost in Appendix D. They do not assert reachability of the stress tapes. The last check compares the stored window pair from Appendix E. Run `node Checks/Collision.js` to recreate both windows. The field table for the separate displacement test is in Extensions/Producer/VisitCounts.tex. Its source is the by object of Guards.json.

## Restricted reads in Appendix E

Run `python3 Checks/ReadPaths.py` from the extracted root. This replays Scan.txt directly, with columns numbered towards the left. It checks excluded sides, masked intermediate positions, sends, length, closing frame and head location. Of the 246 distinct (label, starting bit, distance) obligations, 242 are exercised in the original 60 examples. The extra three-state test jumps over a pair of absent instructions. It exercises distances 3 and 4 of skip0 and skip1 on zero. The combined total is 3,018,438 restricted visits over 35,841,186 binary moves. Full.py also checks the additional test directly against Compact.hex and preserves the 60-case output format. These are binary and abstract checks, not elementary S runs or a proof over all tapes.

### One instruction and the dispatch audit

Run `python3 Checks/Dispatch.py` from the extracted root with assertions enabled. It reads the hexadecimal file directly. Its first test verifies the §7 example on empty input including exact cuts, address, boundary and halt. That example is separate from the totals. The next 60 cases use the machines and inputs of Full.json. For each of the 169 one-state producers use the empty input, 0 and 1, stopping on a missing instruction or at the dispatch after 15 moves. At every dispatch compare all nonzero positions with the reconstructed eight fields and guard. At halt compare the full represented suffix. Expect 567 cases, 7,396 cuts including initial dispatches, 4,552 events, 120 halts and 58,840,330 binary moves. Prefixes carry no conclusion about later halting. The separate ReadPaths.py test also compares every numeric cell of the printed visit table with Guards.json.
