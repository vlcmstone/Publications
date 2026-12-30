# Interpreter layout for Appendix E

Read Universal.hex most significant bit first per digit, ignoring whitespace. Generator U.js uses a one-ended source and the description grammar of Appendix E. Fields are indexed by distance from the right, with positive displacement to the left.

## Layout and initialization

Use distances 0 through 25 from each column's right end, increasing physically leftwards. Marks are unique on their track whenever the corresponding search starts.

|Distance|Field|
|---:|---|
|0,1|Log presence and digit|
|2|Origin|
|3,4,5|Program, PC and unary jump cursor|
|6,7|Simulated head and simulated symbol|
|8,9|Source-copy cursor and destination cursor|
|10,11,12|Unary units, current unit, end of source|
|18,25|Original payload and column occupancy|

The remaining input marks are irrelevant. Boot clears 12 through 0, examining the control bit of each next block. This preserves 18 and 25. At the explicit zero, origin, PC, head and copy destination are set in column zero. Far follows 25 to the first blank column, then moves three columns right and from 25 to 11, skipping the two literal constants. Mark unit cursor 11 on the first prefix letter. For each unary zero mark 10. On the first one mark the next letter as copy source. Each pass removes one unary unit, advances cursor 11 and transfers one payload from 18 to program track 3. Source advances spatially right and destination spatially left. On the last physical input column set 12 rather than moving to another source column. The program thus consists of the specified records with one unused high bit. The bit is never parsed as an instruction because every selected record is in range.

At the unary delimiter return the destination to column zero. Unless source-end is set, copy each remaining digit as two successive tape symbols 1,b, advancing the destination twice. Column count may grow past the input length, but only to the left. Origin flags beyond the input are zero. The first unused tape symbol remains zero. For empty x the high bit already set source-end and no data are copied. At cycle the work configuration is the source initial configuration. No step has crossed the fixed separator.

## Dispatch

Positive offsets go left. Distances 2 through 7 implement the six tracks of the earlier interpreter at stride 26 instead of six. A home first reaches distance 2 then subtracts 26 until the unique origin. A find advances by 26 until a marked field. Read and save the symbol selected by track 6. Locate and erase the PC, skip the first record on scanned one, and inspect the selected control bit. A skip consumes either one field or five fields followed by the unary run and zero. On absence, finish starts from program field 3 and returns to origin. Otherwise read the write, movement and two output fields. Mark track 5 opposite the beginning of the unary destination.

Remove the head mark, write the tape digit, and use the origin test to clamp a move toward smaller indices. Mark the new head. The event detour starts only after returning to the origin and uses distances 0,1,2 exclusively within work. At each occupied log column carry the displaced digit one column farther. After the insertion walk back on 2 and move five cells right to the first cell beyond the base. The guard walk returns four cells left from the base to distance 2. Thus program, cursor, head and work tape survive even when the log overtakes them. An instruction without output bypasses this detour.

Initialize the PC at pair zero. After k unary ones the cursor marks the next unary digit and the PC marks pair k. Consume clears the cursor. On one renew it a column farther, erase the PC, skip two records and mark the next pair. On zero home returns to cycle. The destination bound ensures that a new pair always exists on a one. This proves the cycle induction, including repeated transitions and data cells equal to blank. The cycle entry gives precisely the H_n boundary in Appendix E.

## Exit and expansion

Convert goes from distance 2 to 0. Present writes zero, then val or sentinel writes one. The remaining 24 paired bits are written in reverse order. Header writes all 26. Land preserves the left neighbour and returns directly to end. Both scanned entries there are absent. Only the guard send issues an event. The optional fourth component of generated transitions is diagnostic metadata and is discarded before serialization. Test.js reads the actual saved bits back, compares every record with the generator and uses only the parsed triples for execution.

Each nonzero displacement performs its write on the first unit move. Shared chains write the scanned symbol unchanged and continue monotonically. A zero displacement becomes a left move then right. In particular no expansion enters the absent right cell except the intended guard exit. Sending has unit length. The only possible left overshoot on a stay supplies a represented blank and preserves all tracks. All transitions have just the two directions of §6.

The enumeration is a constructive witness. Its mathematical verification is the preceding simulation argument plus the qualified legal-file lemmas. The generator and the tests are not a kernel derivation.
