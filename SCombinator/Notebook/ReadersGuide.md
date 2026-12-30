# Universal Computation by Head Reduction of the S Combinator Alone
Tommy Goguely · Independent Researcher, France

## One execution

Compare two producers that send 001. One halts and the other loops silently. Their transmitted bits agree forever. Only the first has a completed answer. Follow its journal in Appendix E. The first digit occupies the column at the origin. Appending a digit leaves all older digits in place. At halt read 1, 0, 0 and prepend each block. This builds 1, 01, 001. The sentinel precedes the three data blocks. The separator prevents the old work area from entering the answer.

Section 7 proves one producer simulation. A producer which buffers a complete answer before sending realizes a partial function. A producer which sends indefinitely realizes a stream. The file and frame are identical. Figure 2 and the producer clause of Theorem 1 show where the readings agree. The checked historical witness is existential. The particular implementation is justified by the scan proof and its finite refinement certificate.

## Before commitment

On a framed run of §7, the complete-cell reader can lag behind the local sender. Every digit it writes already belongs to the prefix that the sender has reported. For 001, after 26, 39, 52 and 65 raw letters the reconstructed prefixes are the empty word, 0, 00 and 001. Only commitment certifies completeness. The first raw letter already implies that the producer has halted. This inference requires the synchronized protocol. A divergent producer may send forever, while the terminal reader releases no raw letters.

## Reading route

Theorem 1 fixes the file before the function. Corollary 2 identifies the one-bit observation channel. For the mechanism, follow Lemmas 3–4 and the tag 66 example after Proposition 5, then the table simulation in Proposition 6. Theorem 7 establishes persistence under arbitrary reductions. Theorem 8 and Corollary 9 concern the branching specialization. Lemmas 10–13 in C.7 address a separate finite query. Theorem 14 and Proposition 15 in D give paper proofs of cost and sharing.

## What counts as an answer?

Take a finite tree made of S and application. Contract the first saturated spine prefix, always by S f g x → f x (g x). On the inputs of Theorem 1 there is always such a prefix. It is also the first redex in an ordinary leftmost-outermost traversal. Nothing consults the program to pick the next redex. The trees have no final normal form.

Figure 1 in §4 is a reading key. Follow the query down to the old stack and the edits back up. Pushing 0 changes the top from 1 to 0. Popping it exposes 1 again. The old layers survive. Only the return of a guard determines which layers a later question reaches. Figure 3 illustrates the distinct problem of independent publications.

The theorem in §1 fixes one file before choosing the producer. Section 7 proves its tape simulation and §9 identifies the events on that same execution. Its two choices agree. A producer description compiled from a program number and an input word are its data. The exported functional existence theorem need not choose this particular file. A successful answer is a finite event in an infinite computation. On divergence the event is absent. This is a characterization of partial computable word functions, including the empty word and words ending in zeros.

## Where the computation takes place

* §§2–4. A cell can answer different future requests. A new layer redirects a query to the old or the new representation. Check both residual lists in §8, then use spine factorization in §10. The negative exit restores access to the prior memory even though the tentative write remains physically present.
* §§5–7. The controller reads the serialized table, chooses a row and edits the five stacks inside the reduction. Compiling a channel of length B costs 1,315,029 + 648B unfolded nodes. One ordinary data bit contributes 26 channel bits at fixed program and index. These are size statements. They do not bound the number of contractions by a polynomial in the raw input length.
* §§8–10. The nine-state test detects validation. A separate traversal recovers the word. A reachable answering tree preserves its answer under arbitrary later contractions. The parity theorem has a different scope. Use the head sequence, including its entire prefix.

## A one-bit instrument

A contraction duplicates its third argument and removes one S. If the argument contains l leaves the increment is l − 1. The temporal reader receives only its parity. A zero bit could mean zero, two, or any positive even increment. Instead of testing that bit the reader recognizes complementary 16-bit patterns, uses the seventeenth bit to distinguish probes, and delays commitment by 49 further bits after recognizing the third short probe. At most one successful raw letter is waiting to be transmitted. The complete-cell decoder drops two framing cells, then keeps the fourth letter of each complete 13-letter cell.

When validation occurs at date j the reader has seen exactly j increments. The flat step is the transition from j to j + 1. The terminal windows of the two successful runs in Figure 4 are identical. They cannot recover the earlier letters by themselves.

## What changes with two choices?

Use a different table in the same compiler. A label records an address and configuration, possibly with an answer. The direct view reads the exposed tree. The promoted view can inspect a pending open cut. It never schedules a contraction for the deterministic computation. In Appendix C.3 a physical materialization turns promoted observations into direct ones and transports them along reductions. C.4 proves the two inclusions in the union law separately. A single physical contraction exposes at most one new address. Thus even a detour outside a prepared cube cannot shorten a directed path between comparable vertices.

Parallel outermost rounds with finite intervening paths expose each fixed finite depth. Merely requiring maximal disjoint rounds is weaker. The innermost obstruction in C.6 explains why. The finite query in C.7 tests control and terminal status along regular address sets. Neither the tape nor the output is stored in a finite state. For a short proof, read C.7 first with radius 25 and skip the sharper bound. The key is that each successful search resumes at a strictly smaller original subtree. A fixed number of one-step profiles suffices between resumptions.

## Quick checks

Open S-Combinator-Demonstration.nb in the extracted folder. The first tab distinguishes head and leftmost-outermost reduction. Take 16 steps on 110, 111 or 100. The live prefix is shared. The records tab reports separate long experiments. The examples use small specified machines. They exercise the common S controller on specialized files. The 828-state file of §7 is checked separately by binary simulation.

The scan examples report raw words. Neither is a framed execution of the universal interpreter. Filtering either one-bit word gives the empty word. For a literal 0, skip two 13-bit cells, save bit 29 (zero-based) of the stream and release that zero at length 39. Wait for commitment before accepting it.

For 110 the native reader emitted 0 at 8,182,782,760 and validated it at 8,222,770,291. For 111 both engines validated raw 1 at 8,255,904,263. The proof for 100 is the invariant of a head moving over zeros indefinitely. See §12 and S-Combinator-Reproduction.md for the precise evidence. The two formal checkers accepted the same serialized proof dependencies. This does not certify the presentation code.

## Two clocks, one mechanism

For 110 and 111 the small example has 323 successful rows each, including 66 for loading. Success 322 uses tag 58 or 60. A success is not a single contraction. Appendix A gives the formal lower estimate. Appendix D supplies separate paper arguments for matching asymptotic cost, exponential unfolded growth at completed successes, and an exact shared head machine. A popped third argument needs only a cached parity bit to report the next increment modulo two. The reader receives the bit alone. The RAM bound concerns the specified persistent queues, not a measured cost of the notebook.

## Reading the evidence

For the specialized file on 111 the provisional raw bit precedes validation by 39,987,938 steps. The next 128 steps start with the unique flat contraction. See Evidence/Native111.json for 582 segments. An arbitrary binary string is outside the promise of the optimized reader. Checks/Readers.js gives both a distinguishing string and a finite comparison up to commit on the walk graph. Appendix D is a paper analysis. The free graph uses a structural observation, and only the restricted existential queries in C.7 are claimed regular for W.

The five runs completed by both engines are empty, id, right, 110 and 111. For 111, emission at 8,215,916,325 precedes validation at 8,255,904,263. The native record ends at 8,255,904,391 and includes 105 matching Node samples. Checks/ReplayPairs.js compares the records. Section 13 explains how the structural reader can follow a single path after bottom-up labelling.

## One answer, two independent observations

At date j, compare the structural reading with the word preceding the first commit in the output on exactly j increment bits. With no commit the answer is undefined, even if some bits have already been written. The same complete-cell filter serves both routes. The next step, outside the prefix, is flat at the first successful date.

The 79-step free detour fools the table implementation. The pattern construction stays silent on those bits. A different argument in §11 uses two sides of a cube to show why parity cannot identify every intermediate address in free reduction. This leaves deterministic word recovery intact. Appendix C.3 identifies materialization as a closure on terms. The finite tests in C.7 can recover all control and terminal flags up to any fixed depth, with a different automaton for each depth.

## Two checks on the proof

In §4, count future requests before counting physical nodes. After the small drain two physical entries pay for three requests. The expansion is on the left only. In §13, a finite tree labelling followed by a single descent reads the result. A fixed program parses the index suffix, so the variable data really come first in the serialized input.

Section 8 describes the common terminal. Its long runs of ones measure elapsed progress after validation. The same increments follow different outputs, so this clock cannot recover a missed word.


## What do eleven bits tell us?

The word `00011101111` occurs exactly once on success and never on divergence. It confirms termination without giving the answer. The synchronized reader has already returned the word at the first successful date j.

| Date | What has been observed |
|---|---|
| j + 1 | The unique flat step has occurred. Its parity alone does not identify it. |
| j + 2 | The preceding probe suffix and two zeros complete a fast pattern. |
| j + 12 | The eleven-bit signature is complete. |
| j + 27 | The original 26-bit signature is complete. |

The longer signature can be proved using just the graph of §9. To justify the shorter one, Appendix B tracks the last cell and the writer exit. One run of the one-state halt file on tape 1 rules out every shorter factor alarm for the full family of §6. The eleven-bit signature also works for the fixed universal file. Its minimality on that narrower domain is open.


With maximum factor length eleven, twelve steps is also the best worst-case delay on this full family. On the single witness every shorter candidate has already occurred, and only the stated word survives at length eleven. This argument concerns unconditional occurrence alarms. It imposes no delay on the protocol reader.

## Which examples give different final words?

Figure 4 follows raw emissions. The two single-bit raw outputs both become the empty word under the complete-cell filter. For distinct final answers, turn to “From raw bits to nonempty words” in §12. In the move pair, changing just tape square 2 selects the reading origin. The first 39 bits complete a frame, and the 40th bit of move1 cannot change its output. These are specialized machines.

## What was checked?

|Evidence|Scope|Where to look|
|---|---|---|
|Formal statements|Fixed interpreter, partial functions, chosen readers, multiway contract and concrete cube|Lean/F50Results.lean and the predicate definitions indexed in Claims.md|
|Deduction from the formal statements|Specializing a universally quantified file or input, forgetting a component of a conjunction|Check the hypotheses of the relevant root first|
|Paper proof|Terminal dynamics and asymptotics, per-sweep time, protected left suffix|Appendices B and D, with the list calculus of §2|
|Paper and finite computation|Graph inclusion, products, signatures, physical factor length and delay|Appendix B and Checks/Physical.js, Checks/Witness.js|
|Parity replay|Two pairs of nonempty outputs under head reduction|Checks/Nonempty.cpp and Evidence/Nonempty.txt|
|Measurements|Paired runs on concrete tables|Checks/ReplayPairs.js and the records it reads|

A useful test when reading the proof is to ask whether a calculation needs the answer to a continuation or the actual path leading to it. Only the latter supplies a clock. In Appendix B a negative exit on a shorter list supplies the path needed to recover an individual cell.


## Reading beyond the first answer

Read the unnumbered theorem at the end of §9 with the example 001 in Appendix E. The two leading zeros occupy real columns. Read left to right after the first two blocks to recover 001. The same interpreter can keep sending bits forever or close the word on halting. Ask what happens when a machine writes at the first unrepresented cell. An explicit zero already occupies a cell. Writing to it has a different signature. Appendix E uses this difference to send bits even if the computation never finishes. Look at the 17 most recent parities and four earlier ones in a window of 53,738. A new observer needs a full window and cannot recover earlier events. Its data are irrevocable. The ordinary completed-word reader can still be waiting.

In Appendix C separate three questions. Can a chosen part be displayed again later? C.3 reserves one silent contraction for precisely this purpose. Must a specified path eventually show each finite depth? Cofinality suffices. Can the number of rounds be bounded in advance? C.6 counts segments that reach descendants of the parallel outermost result. Merely choosing a maximal set of disjoint contractions does not suffice.

These extensions use the same physical operations as the main paper. They have separate proofs and limited, independent Lean checks. They do not enlarge the seven-root export.

## Seeing a zero

In §12 compare two inputs to the same one-state machine. Both read zero. Only one writes a previously absent cell. The Progressive tab applies Appendix E to recorded windows, including this pair. A silent window records the absence of an event at one instant. The tape invariant explains why the explicitly initialized example remains silent forever.


## Independent checks

Start with python3 Checks/Quick.py. The optional node Checks/Collision.js replays the two one-state witnesses from the seeds. At their respective first sends the older of the 53,738 samples distinguishes the two answers. No shorter suffix can do so under that contract. The check concerns the class of deterministic files. The physical replay of the entire universal program is outside these experiments.

## Two tests of the claims

In Section 11 choose two unpublished siblings. Exact extension realizes either order. To prescribe an entire history, list the desired addresses with parents first and apply Appendix C.3 one address at a time. This selects a reduction. It cannot force an arbitrary schedule to publish both.

In Appendix D consider the producer that emits on every step at the left endpoint. Its r-th event takes order r⁴ head contractions in this implementation. The exponent is attained before any final answer exists. A silent producer need not have an r-th event at all.

## Tracing a single bit

The reading map before Theorem 1 distinguishes producer steps, binary moves, controller successes and head contractions. In §7 use the producer with description 11111100001 on empty input. Its only send occurs on binary move 20,222. The controller handles the absent right cell at tag 63. Appendix E distinguishes this writer by growth parity. The return to dispatch occurs at binary move 21,226. The later terminal frame decodes to the same one-bit word. These are binary checks and a mathematical identification of the writer, not a measured date on the S trajectory.

For the proof boundaries, C.4 traces one chosen pair backwards, D.2 charges a surviving right entry within one trial, and E separates the induction on scan positions from the finite file check. The last table in E counts restrictions, not frequencies in a sample.

## Two consequences worth checking

**A cube already present in a disjoint family (§11 and C.5).** Fix a reachable term x and a finite family B of pairwise disjoint redex occurrences in its unfolded tree. Let E be the set of addresses gained by W after the family contracts. By (5), for each e in E some single occurrence in B adds e. Choose one per address. The choices are distinct by atomicity. Every strict ancestor of e is already present, since a single step adds at most one address and the result is prefix closed. The new addresses are therefore incomparable.

For each subset F of E contract just its chosen occurrences. Disjointness gives the same tree in every order. Applying (5) to this subfamily gives exactly F as the new addresses, with the correct labels by soundness. Distinct subsets give distinct terms. From F to a superset G the remaining chosen steps suffice, and every directed path needs at least the number of addresses in G outside F by atomicity. Persistence forbids any path losing an address. This includes the empty family. The top has the same W view as the full contraction of B, although the trees may differ. This deduction in C.5 is a paper corollary for W alone. This deduction uses the union law. The separate preparation in C.5 remains necessary to guarantee events prescribed in advance.

**Queue boundaries (D.5).** Omit an empty segment when pushing. In a singleton queue the front and schedule are the same one-element list and the rear is empty. This gives one unit of schedule for the first removal. No update may alter a shared queue in place.
