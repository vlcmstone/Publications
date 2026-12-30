# S Combinator Explorer

Download [the page](../S-Combinator-Explorer.html) and open it locally in a current browser. No installation, account, network or remote computation is needed. Links to the paper and other documents open GitHub only if followed.

## A three-minute visit

1. Compare the first and third choices of the duplicated argument. Both give an even increment, but only one has zero growth.
2. Follow the orange bit through the first sixteen steps. Change the recorded tape at the end of the run. The same final bits validate different previously emitted letters.
3. Choose **Find first differences**. The browser builds the three seeds and performs head contractions, with no lookup of recorded observations. Then choose one tape to inspect exact integers, even beyond the precision of a JavaScript number.
4. Contract the two occurrences in either order. The two paths meet at the same tree.

The opening sequence and the terminal window have individual playback controls. Reset holds the first frame. Restart plays from the beginning. Changing between 110 and 111 keeps the same relative position. Choosing 100 closes the terminal view. The recorded playback pauses in a hidden tab. Live work stops there, as it does with Stop. No live calculation certifies a final word in this short experiment.

## How the computation fits in memory

[The machine](Head.js) stores an application and the two indices of its immutable children. It represents the spine separately. Popping f, g and x, pushing g x and x, and descending f represents precisely f x (g x) with the old suffix. Changing one occurrence never changes the other. The detailed run uses integer leaf counts, checks the sum on the spine at each displayed boundary and reports the number of stored nodes including unused constructor allocations. This count is neither the number of nodes of the unfolded tree nor a measurement of process memory.

For a pair of tapes let d be the second leaf count minus the first. Static subtrees have exact counts. Index a newly allocated application by the step that created it. If the two corresponding children have known differences, their sum gives d at that application. Induction on creation time proves the rule. A zero is stored separately from an unknown comparison. A required unknown stops the calculation. Before the first unequal increment, comparing the arguments x suffices because the two subtracted ones cancel. The parity of every live application is computed independently by addition modulo two, even after growth has differed. The finite reader receives just one bit per contraction.

| Tapes in order | First unequal increment | Difference | First unequal parity | Bits | States after this step |
|---|---:|---:|---:|---|---|
| 110, 100 | 311,996 | −24 | 312,005 | 0, 1 | q7, q12 |
| 111, 100 | 311,996 | −24 | 312,005 | 0, 1 | q7, q12 |
| 110, 111 | 316,056 | +24 | 316,065 | 1, 0 | q12, q7 |

The first state difference occurs at the first parity difference for each pair. Step k consumes bit k − 1. The input has measurable effects well before the first output. The 100 machine runs right forever after erasing the leading one and passing the two zeros. Its divergence is a property of the source program.

## Reproduce the comparison

Use Python 3.10 or later and Node.js with BigInt support in this directory.

```sh
python3 -B Check.py
python3 -B Check.py --full
```

The optional second command also compares every increment, parity and state through 316,065 by maintaining all sizes independently as full integers. It uses considerably more memory. Both computations share the seed constructor and transition table. Their agreement tests the optimization and cannot substitute for a proof of the compiler.

## Rebuild the pages

Use the complete SCombinator directory. From Explorer run the following command with a fresh output directory.

```sh
python3 -B Build.py output
```

The generator builds the full page and a script-free guide from the same trees and observations. The latter is designed for optional cloud viewing. Its manual steps and recorded playback do not execute the live machine.

## Sources of the observations

* The generator compares the finite table with [the Wolfram Language implementation](../Verification/WolframLanguage/Fixed50.wl). State numbers are one-based starting with q1.
* [The small runs](Steps.json) contain the initial states, sixteen exact steps for each tape and the trees of the square.
* [Short records](../Verification/Evidence/LongInputs.json), [110](../Verification/Evidence/Long110.json) and [111](../Verification/Evidence/Long111.json) give samples, event indices and committed words. Separate [native 110](../Verification/Evidence/Native110.json) and [native 111](../Verification/Evidence/Native111.json) observations confirm the times and raw answers. Running checksums do not supply absolute leaf totals.
* In the 64 bits ending at validation, enumerate uncommitted starts consistent with silence on the first 63 bits and commitment to q104 on the last bit. Eight candidates agree after six letters. This fixes 58 transitions. The word already sent comes from the earlier record. A common suffix cannot recover the preceding word.
