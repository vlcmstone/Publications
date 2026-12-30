# Proof index

Parenthesized counts give the size of each transitive dependency closure including its root. They are distinct from declaration row IDs. Root numbers below identify transitive inclusion in the same checked export. They do not assert that a declaration implies the surrounding section in isolation. See Evidence/Seven.json and Evidence/Dependencies.tsv (zero-based edges). Paper derivations, examples, numeric records and executable code require separate checks.

1. Fixed50.AllTables (9398)
2. Fixed50.Eight.showcase (5509)
3. Fixed50.LiteralBoundary (6198)
4. Fixed50.Replay.direct (5853)
5. Fixed50.SourceRestriction (5692)
6. Fixed50.Universality (16313)
7. Fixed50.WindowProof.direct (16470)

|Topic and scope|Declaration|Roots|Direct dependencies (row ids)|
|---|---|---|---|
|Universal interpreter on compiled inputs|Fixed50.Universality|6|0, 1, 3, 17, 20, 24, 26, 31, 32, 86, 87, 91, 96, 101, 109, 116, 133, 138, 142, 179, 223, 224, 226, 259, 323, 326, 327, 334, 349, 350, 402, 512, 524, 546, 550, 827, 1306, 1583, 1584, 1585, 1588, 1589, 1615, 1664, 2003, 2108, 2117, 2362, 2363, 2377, 2448, 2449, 2454, 2457, 2460, 2463, 2502, 2585, 2588, 4120, 4346, 4357, 4358, 4359, 4404, 4412, 4679, 4818, 4858, 4867, 4868, 4879, 4880, 4884, 4893, 4894, 4922, 4923, 4924, 5079, 5080, 5087, 5088, 5089, 5090, 5091, 5092, 5093, 5094, 5097, 5148, 5159, 5337, 5338, 5339, 5340, 5347, 5748, 6466, 6469, 6472, 11798, 11851, 11852, 12240, 12325, 12708, 12805, 12906, 12979, 15650, 15651, 16306, 16307, 16308, 16309, 16310, 16311|
|Uniform tables|Fixed50.AllTables|1|3, 6502, 15167, 16305|
|Literal boundary|Fixed50.LiteralBoundary|3|223, 16305, 16314, 16324, 16389|
|Source restriction|Fixed50.SourceRestriction|5|223, 16305, 16401, 16407, 16533|
|Recorded specialization|Fixed50.Replay.direct|4|16305, 16548, 16565|
|Window specialization|Fixed50.WindowProof.direct|7|3, 20, 32, 16305, 16306, 16593, 16603, 16605, 16728, 16729|
|Eight prepared directions|Fixed50.Eight.showcase|2|0, 1, 3, 17, 20, 22, 28, 33, 69, 78, 79, 86, 87, 109, 223, 224, 226, 326, 327, 349, 402, 760, 1306, 1583, 1589, 2003, 2021, 2117, 2448, 2449, 5097, 5351, 5352, 5617, 5637, 5650, 5651, 5655, 15005, 15011, 16732, 16733, 16734, 16735, 16739, 16740, 16742, 16743, 16744, 16773, 16774, 16806, 16807, 16810, 16813|
|Memory laws|Fixed50.Reserves.laws|1,2,3,4,5,6,7|32, 1705, 2003, 6498, 6499, 16036, 16156, 16242, 16293, 16304|
|Structural classes|Fixed50.Nine.stable|6,7|0, 3, 10, 16, 20, 22, 24, 26, 32, 33, 78, 79, 86, 87, 109, 110, 111, 156, 179, 223, 224, 226, 259, 323, 326, 327, 333, 349, 402, 524, 546, 550, 827, 1585, 1588, 1589, 1590, 1659, 1664, 2003, 2021, 2071, 2094, 2101, 2106, 2108, 2111, 2114, 2118, 2125, 2127, 2134, 2135, 2136, 2406, 5087, 11784, 12330, 12339|
|Compact observation|Fixed50.Compact.point|6,7|3, 24, 26, 32, 109, 115, 117, 179, 223, 226, 259, 323, 337, 349, 1585, 1589, 2003, 2407, 2463, 4880, 4884, 4924, 5079, 5080, 5087, 5202, 12355, 12905|
|Validation timing|Fixed50.Certification.timing|6,7|3, 17, 31, 1589, 2585, 4359, 6498, 6503, 15402|
|Cost with stated parameters|Fixed50.Quadratic.invoiceUsing|6,7|3, 20, 32, 33, 34, 42, 47, 61, 78, 79, 86, 87, 91, 96, 101, 109, 133, 138, 142, 156, 179, 203, 223, 224, 226, 259, 260, 306, 326, 327, 524, 827, 832, 1306, 1589, 1677, 1700, 1702, 1707, 1712, 1713, 1726, 1738, 1807, 1809, 1811, 1815, 1816, 1819, 1820, 2002, 2362, 5261, 5721, 5730, 5739, 5740, 5741, 5742, 6498, 10817, 12363, 12365, 15179, 15181, 15182, 15183, 15264, 15279, 15280, 15296, 15320, 15323, 15386, 15392, 15393, 15394|
|Input scaling|Fixed50.TimeScale.inputUsing|6,7|0, 1, 3, 10, 16, 17, 24, 25, 26, 31, 32, 78, 79, 86, 87, 91, 96, 101, 109, 127, 156, 211, 216, 221, 223, 224, 326, 327, 349, 350, 402, 546, 827, 832, 1583, 1584, 1585, 1588, 1589, 1664, 2003, 2021, 2079, 2106, 2108, 2111, 2118, 2363, 2368, 2371, 2407, 2458, 2460, 2463, 2496, 2497, 2585, 5725, 5744, 5747, 6498, 11172, 11811, 12188, 12240, 12679, 15352, 15400, 15401|
|Early comparison|Relay.Early.Mount.compare|1,6,7|0, 3, 24, 26, 28, 29, 32, 109, 110, 112, 113, 115, 117, 119, 169, 179, 223, 224, 226, 259, 323, 346, 402, 817, 2003, 2021, 3148, 3959, 5363, 5371, 5425, 5431, 13920, 13924, 13985|
|Patch order|Relay.Early.Patch.monotone|1,6,7|0, 3, 24, 25, 26, 28, 29, 32, 109, 110, 112, 113, 115, 117, 168, 169, 179, 180, 223, 226, 402, 460, 524, 817, 2003, 2005, 2021, 5363, 5371, 5418, 5423, 5425, 5429, 5430, 5431, 5432, 5433, 5434, 5435, 10103, 10105, 10106, 13919, 13922, 13928, 13986, 14069, 14070|
|Materialization|Fixed50.View.materialVia|1,6,7|3, 17, 24, 36, 109, 117, 223, 224, 346, 1589, 2003, 2021, 5352, 5356, 5394, 5408, 5432, 6498, 10103, 13928, 13957, 13960|
|Observation order|Fixed50.View.monotoneVia|1,6,7|3, 17, 24, 36, 109, 179, 259, 323, 1589, 2003, 2021, 5352, 5356, 5357, 5394, 5408, 5432, 6498, 10103, 13928, 13957, 14071|
|Site extension|Fixed50.Sites.increaseVia|1,6,7|0, 3, 17, 24, 26, 36, 79, 109, 223, 226, 402, 559, 1589, 2003, 2021, 5352, 5356, 5357, 5394, 5406, 5408, 5432, 6498, 10103, 13867, 13963, 14072|
|Journal promotion|Fixed50.Journal.promotedVia|1,6,7|0, 3, 17, 24, 26, 36, 79, 109, 179, 223, 224, 226, 327, 402, 524, 559, 1589, 2003, 2021, 2022, 5352, 5356, 5357, 5394, 5406, 5408, 5416, 5432, 6498, 10103, 12983, 13852, 13867, 13928, 13963, 14014, 14066, 14067, 14073|
|One primitive publication|Fixed50.PhysicalUnion.primitiveVia|1,6,7|0, 3, 17, 20, 22, 24, 26, 32, 33, 36, 42, 47, 61, 109, 117, 154, 156, 179, 223, 224, 226, 259, 271, 323, 333, 349, 352, 546, 550, 647, 1577, 1589, 2003, 2021, 4679, 5302, 5352, 5356, 5408, 5617, 5627, 5628, 5629, 5696, 6001, 6498, 7701, 10103, 11111, 14702, 14723, 14724, 14745, 14796, 14823, 14824, 14884, 14889, 14890|
|Disjoint contractions|Fixed50.PhysicalUnion.union_WVia|1,6,7|0, 1, 3, 17, 20, 21, 22, 24, 26, 32, 33, 36, 42, 47, 61, 79, 109, 111, 154, 156, 161, 163, 170, 179, 223, 224, 226, 259, 271, 306, 323, 326, 327, 333, 334, 335, 337, 342, 345, 346, 349, 350, 354, 362, 365, 402, 524, 531, 537, 550, 773, 827, 832, 1589, 1847, 1876, 1878, 1915, 1928, 1935, 1963, 2000, 2003, 2021, 2022, 5302, 5352, 5356, 5408, 5416, 5617, 5627, 5628, 5629, 5650, 6498, 10103, 13853, 13854, 14074, 14702, 14796, 14864, 14870, 14891, 14892|
|Single accessible edge|Fixed50.PhysicalUnion.atomic_WVia|1,6,7|0, 3, 17, 20, 22, 32, 33, 34, 36, 42, 47, 61, 86, 87, 109, 115, 154, 156, 170, 179, 223, 226, 271, 326, 327, 330, 333, 345, 346, 349, 356, 402, 424, 827, 832, 1589, 2003, 2016, 2021, 4979, 5302, 5352, 5617, 5627, 5628, 5629, 6041, 6042, 6498, 14702, 14891, 14896|
|Prepared directed distance|Fixed50.Cube.cube_distance|1,2,6,7|3, 32, 78, 79, 223, 224, 326, 2003, 5617, 5637, 5650, 5651, 5655, 14999, 15004|
|Admissible frontier|Fixed50.FrontierProof.hypercubeVia|1,6,7|0, 1, 3, 17, 20, 21, 24, 32, 36, 78, 79, 86, 87, 109, 179, 223, 224, 226, 349, 402, 524, 827, 832, 1306, 1322, 1327, 1589, 2003, 2021, 2312, 4201, 4271, 4564, 5302, 5352, 5356, 5408, 5617, 5630, 5631, 5637, 5648, 5649, 5650, 5651, 5655, 5657, 5762, 5766, 6498, 7742, 8229, 14974, 14977, 15005, 15007, 15010, 15011, 15020|
|Section relative to start|Fixed50.SectionProof.prefix_sectionVia|1,6,7|0, 1, 3, 17, 24, 36, 37, 109, 223, 224, 326, 327, 349, 350, 402, 1577, 1589, 2003, 2016, 2021, 5352, 5356, 5394, 5408, 5432, 5658, 5663, 5664, 5672, 5673, 5674, 5675, 5696, 6498, 10103, 13957, 13971, 14728, 15022, 15025, 15026, 15027, 15030, 15059, 15061, 15073, 15074, 15078, 15083, 15089, 15090, 15093, 15103|
|Strategies|Fixed50.InnerProof.contrastVia|1,6,7|0, 1, 3, 10, 16, 17, 20, 21, 22, 24, 25, 26, 32, 36, 78, 79, 86, 87, 109, 156, 223, 224, 271, 326, 327, 333, 349, 550, 559, 647, 1583, 1589, 1613, 1614, 1815, 2003, 2021, 2071, 2094, 2101, 2106, 2108, 2111, 2114, 2118, 2125, 2127, 2134, 2135, 2362, 5352, 5464, 6498, 14183, 14186, 14191, 14240, 15164|
|Maximal wave separation|Fixed50.Waves.separationVia|1,6,7|0, 1, 3, 17, 20, 24, 25, 26, 32, 33, 34, 36, 78, 79, 86, 87, 109, 154, 156, 168, 170, 179, 180, 223, 224, 226, 271, 327, 345, 346, 402, 424, 460, 524, 559, 1306, 1589, 1614, 2003, 2021, 2022, 2071, 2134, 2831, 4158, 5037, 5352, 5356, 5394, 5406, 5408, 5410, 5416, 5436, 5440, 5454, 5464, 5468, 6498, 14092, 14175, 14186, 14248, 14250, 14694|
|Finite cache hypotheses|Relay.Cache.regular|1,6,7|0, 1, 3, 86, 87, 109, 116, 259, 2003, 5477, 5483, 5488, 5513, 5594, 14258, 14507|
|Local restart|Fixed50.Budget.local_head_budget|1,6,7|3, 10, 16, 24, 26, 69, 78, 79, 86, 87, 91, 96, 101, 109, 133, 138, 142, 156, 179, 203, 259, 260, 323, 326, 524, 2003, 2087, 5097, 5398, 5418, 5423, 5567, 13030, 13049, 13056, 13480, 13950, 14392, 14394, 14395, 14427, 14481, 14510, 14513, 14555, 14556, 14558, 14560, 14565, 14566, 14568|
|Supported query|Fixed50.Queries.recognized|1,6,7|3, 10, 16, 18, 20, 86, 87, 5477, 5489, 5493, 5513, 5523, 5594, 5596, 14259, 14508|
|Joint table and materialization invariant|Fixed50.Queries.both|1,6,7|3, 17, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 37, 57, 62, 86, 87, 109, 110, 115, 116, 117, 152, 179, 223, 224, 226, 259, 323, 326, 327, 342, 459, 524, 817, 1591, 1648, 2003, 2021, 4004, 4005, 4006, 4008, 5356, 5359, 5363, 5371, 5372, 5373, 5390, 5391, 5393, 5418, 5429, 5430, 5431, 5432, 5435, 5477, 5490, 5520, 5575, 5595, 5602, 5604, 5605, 5607, 5706, 5708, 13920, 13927, 13928, 13938, 13939, 13943, 14292, 14510, 14514, 14519, 14520, 14521, 14527, 14528, 14529, 14549, 14554, 14571, 14588, 14589|
|Exact query|Fixed50.Queries.exactWVia|1,6,7|0, 3, 10, 16, 17, 18, 20, 22, 24, 26, 36, 37, 79, 86, 87, 109, 116, 117, 179, 223, 224, 226, 259, 323, 327, 349, 402, 559, 906, 1577, 1589, 1591, 1596, 1614, 2003, 2021, 5352, 5356, 5372, 5390, 5393, 5394, 5406, 5408, 5432, 5477, 5492, 5595, 5596, 5600, 5604, 5607, 5707, 6498, 10103, 13867, 13928, 13932, 13963, 14292, 14514, 14519, 14520, 14590, 14591|
|Door freshness|Relay.Fresh.Door.read|1,6,7|0, 3, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 42, 47, 61, 86, 87, 109, 110, 112, 113, 115, 116, 117, 154, 156, 168, 169, 179, 180, 223, 224, 226, 259, 323, 327, 402, 460, 524, 760, 817, 827, 832, 2003, 2004, 2005, 2021, 2071, 2087, 5363, 5371, 5417, 5425, 5430, 12984, 13003, 13004, 13011, 13024, 13028, 13680, 13781, 14675|
|Paid site|Fixed50.PhysicalUnion.paidFreshVia|1,6,7|0, 1, 3, 17, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 36, 109, 110, 115, 116, 117, 152, 156, 168, 223, 224, 226, 326, 327, 333, 337, 349, 402, 550, 817, 2003, 2021, 5363, 5371, 5372, 5390, 5417, 5418, 5423, 5429, 5431, 5432, 5617, 6498, 10103, 13883, 13920, 13958, 13971, 13972, 14717, 14718, 14719, 14724, 14728, 14731, 14732, 14733, 14734, 14735, 14738, 14745, 14748, 14749, 14751, 14753, 14754, 14765, 14770, 14796, 14805, 14806, 14807, 14809, 14810|

## Appendix C.7 • dependency order

The 25-step argument is a paper lemma. The abstract profile admits any fixed radius with the restart property. The export specializes to 19. A check of all finite inputs through a given size is not used as a completeness premise. The following rows identify dependencies in Evidence/Dependencies.tsv. The root numbers are those used above.

|Paper step|Declaration|ID|Roots|
|---|---|---|---|
|Expose or pay|Relay.Tagged.expose|13511|1,6,7|
|Project a segment|Relay.Tagged.Wide.interval|13515|1,6,7|
|Strip the outside fields|Relay.Tagged.Wide.strip|13521|1,6,7|
|Column comparison|Relay.Intact.coloured|13619|1,6,7|
|B offsets|Relay.Intact.bopPaint|13621|1,6,7|
|G offsets|Relay.Intact.cPaint|13633|1,6,7|
|Exceptional twenty|Relay.Tagged.twenty|13531|1,6,7|
|Window|Relay.Tagged.getWindow|13532|1,6,7|
|Composition|Relay.Occurrence.Bound.join|13324|1,6,7|
|Gate|Relay.Occurrence.Door.closed|14677|1,6,7|
|Initial 13|Fixed50.Screen.paidBoot|14673|1,6,7|
|Sites|Fixed50.Screen.siteRegionVia|14688|1,6,7|
|Local condition|Fixed50.Screen.boundVia|14689|1,6,7|
|Actual restart|Relay.Occurrence.strictRestart|14600|1,6,7|
|Extend|Relay.Tagged.extendSeek|14419|1,6,7|
|Recover|Relay.Tagged.recoverSeek|14618|1,6,7|
|Guard|Fixed50.Location.histGuard|14615|1,6,7|
|Size induction|Fixed50.Location.discovery|14629|1,6,7|
|Local certificate|Fixed50.Location.exactSearch|14631|1,6,7|
|Height conversion|Fixed50.Budget.local_head_budget|14569|1,6,7|
|Synthesis|Relay.Cache.regular|14508|1,6,7|
|Structural acceptance|Fixed50.Queries.recognized|14509|1,6,7|
|Read and materialize|Fixed50.Queries.both|14590|1,6,7|
|Query agreement|Fixed50.Queries.exactWVia|14592|1,6,7|
|Assembly|Fixed50.Screen.regularVia|14690|1,6,7|

## Additional claims outside the common proof export

|Location|Claim and hypotheses|Support and scope|
|---|---|---|
|§4 Fig. 1|A port answers through saved edits|Semantic illustration of §§2–4. No graph mutation or new theorem|
|§12 Fig. 3|323 winning rows on each specified tape|Checks/Controller.js counts the table of §5, not a head trace|
|D.1–2|Two-sided time at positive success boundaries and validation|Paper. Fixed50.Quadratic.invoiceUsing concerns the lower invoice with Simulation.Laws and a terminating journey. It does not certify the new upper estimate.|
|D.3|Source-time conversion|Paper upper bound. Fixed50.SourceClock.costUsing and Fixed50.TimeScale.stampUsing provide the lower comparisons under their respective premises.|
|D.4|Upper recurrence for two consecutive head steps and lower recurrence on compiled carriers|Paper. Open spine identities of §§2–3, not an inference from observational equivalence.|
|D.5|Linear time and space in seed nodes plus steps|Paper under word-RAM assumptions and memoized queues. No claim about runtime of the supplied engines.|
|D.6|Constant incremental parity and fixed finite algebras|Paper implementation lemma. The earlier finite-state reading theorems concern the input stream.|

## Numbered arguments

Numbers refer to the paper. Root membership is transitive, as in the table above.

|Results|Evidence and limitation|
|---|---|
|1–2, 7|Fixed50.Universality, AnswersAt and the structural and temporal observations. Use the same index on every input. The free graph uses the persistence argument of §10.|
|3–6|Open substitution, conditional return and uniform packet composition in §§2–6. See F50Lawful.lean and the table specializations under AllTables. Checks/Packets.js checks the example, not the induction.|
|8–9|PhysicalUnion.atomic_WVia, PhysicalUnion.union_WVia, FrontierProof.hypercubeVia and Cube.cube_distance with the premises indexed above.|
|10–13|Screen.regularVia, Budget.local_head_budget and Queries.exactWVia. The four-lemma decomposition is on paper. Radius 25 suffices, 19 is the refinement.|
|14–15|Appendix D, separate from the formal export. See scope table above.|

## Additional proof obligations

|Location|Statement and domain|Evidence|
|---|---|---|
|§2, §4, D.2|Extension of a finite prefix derivation excluding bottom exits, with arbitrary unchanged tails|Paper induction on the four rules. Packets.js checks tag 66.|
|§8, §10|Substitution conditions before first flag, preservation in developments, factorization of targets|Paper decomposition of the structural safety argument. See the first root table for formal endpoints.|
|§9, B|Prefix comparison to first commit on the supplied graph and unrestricted counterword|Checks/Readers.js and Evidence/Readers.json. Separate from the export.|
|§9|Early versus complete validated word on well-formed tables|See F50CellLag.lean, namespace Fixed50.CellLag, especially table. The separate lemma is outside the seven-root closure.|
|§12|Segment continuity and sampled agreement for two specific tapes|Evidence/Native110.json and Evidence/Native111.json, verify.py. No code refinement theorem.|
|§12|Five complete pairs of executions|Checks/ReplayPairs.js compares records. The 90 and 105 sampled triples are separate from the proof of persistence.|
|§13|Structural readout by one descending path after finite bottom-up labelling|Paper translation of §§7–8 into the reader convention in [10, §2.2]. No change to the seven roots.|
|Corollary 2, §9|Equality at each date on the compiled head sequence, with the first output retained|Fixed50.CellStream.simultaneous (roots 3,6,7) under Both and Numeric.sync, Fixed50.CellStream.atSignal and Fixed50.ExactDecoders.simultaneous. Pattern implementation via §9 and Readers.js, not syntactic identity with the table.|
|§10|The 79-step false alarm belongs to the table|Evidence/Reserve.json, Evidence/NativeDetour.json, WolframLanguage/Detour.wls, Checks/Readers.js. Recorded example only.|
|§11|Equal choices give the same attainable decoded word by terminal projection|Paper corollary of §§6–7 and Theorem 8. No same-date assertion for the views.|
|§11|Parity cannot recover every intermediate W on free paths|Paper proof from Corollary 9 with three independent directions.|
|C.3|Least materialized descendant and minimum direct reading|Paper consequence of term transport and idempotence in C.3. See Fixed50.View.materialVia and Fixed50.View.monotoneVia for the underlying view results.|
|C.7|Finite product up to any preassigned depth, retaining controls and terminal flags|Paper consequence of Lemma 13 and Fixed50.Queries.exactWVia. No full label recovery.|

|Location|Additional claim|Basis and scope|
|---|---|---|
|§4, D.2|Marked left demand simulates literal consumption|Paper induction, two free tails. No physical equality or unrestricted right substitution. Checks/Terminal.js tests homogeneous forests.|
|§12|One-bit raw outputs filter to epsilon. A framed zero is released at length 39.|Filter definition, Checks/Terminal.js and ReplayPairs.js. Specialized tables only.|
|§13|Single descent and suffix-index representation|Paper corollary of the main result and last-hole contexts. Parsing tests are finite.|
|§8 and Appendix B|Exact terminal blocks, synchronization and leaf asymptotic|Paper proposition. Checks/Terminal.js compares Blind.json and checks 1,000 blocks. No new kernel claim.|


**§9 and Appendix B, single-word corollary.** Paper consequence of the main theorem, the graph inclusion of §9 and the terminal formula in §8. Checks/Marker26.js verifies graph exclusion and boundary cases. This corollary is outside the seven-root export.

**Appendix B, length and delay.** Paper proof and finite computation. Identities.js regenerates the arc multiset from open templates. Minimum.js enumerates terminal factors in the forward direction. Frontier.js tests suffixes backwards, checks the reduced and full graphs, and constructs the restricted Moore machine. Evidence/Frontier.json records the results. The 27-state lower bound on unrestricted binary inputs is a prefix argument. The 26-state construction is an upper bound on the graph promise. This graph calculation alone establishes neither a restricted state minimum nor physical optimality. The next proposition treats physical factor length separately. None of these new calculations is attributed to the Lean export.

**Appendix B, physical runs.** Scope is all legal deterministic files of §6. The two parity restrictions are a paper argument using §§2–5. Checks/Physical.js regenerates the refined graph and checks its product. Checks/Witness.js is the finite positive evidence for the lower bound. It uses a single run of the one-state halt file on tape 1. Evidence/WindowPositions.json records pre-cut occurrences. The eleven-bit test in §9 uses this refined exclusion proof for sufficiency. Neither lower bound nor uniqueness is asserted for the fixed universal file in isolation. No proof-kernel coverage is claimed.

**Operational proof obligations.** Section 2 distinguishes a finite list path from transport of a terminating observation. See Lean/RelaySegment.lean for checked segments and their interpretation. Section 4 lifts literal demands by tracking the remaining forest. Appendix B restores one left occurrence after deriving the shorter exit. The proof of refined graph membership uses that path and the open writer calculation. Appendix D counts explicit segments and projection weights. These are paper arguments.

**Sharp delay.** For unconditional alarms by nonempty factors of length at most eleven over all deterministic §6 runs, the least worst-case delay is twelve. The witness excludes every earlier first hit, including boundary windows. The upper bound uses the refined graph and the infinite terminal formula. Evidence and exclusions are exactly those of the preceding physical proposition. This corollary has no separate Lean root.

**Reading the export.** Lean/F50Results.lean states all seven endpoints. Universality binds the table before the function and uses AnswersAt and Reports. AllTables packages Certification.Multiway. LiteralBoundary conjoins Offset.Domain and Offset.Boundary. SourceRestriction conjoins GuardLimit.ValidService and GuardLimit.Spurious. Replay.direct supplies Replay.Graph, WindowProof.direct supplies WindowProof.Claim, and Eight.showcase asserts a prepared layout with counts and comparable distances. Check the named predicates before transferring an implication to a different scheduling, input or observation model. The number of imported declarations is not a measure of paper coverage.

### Nonempty words in §12

The four additional traces are C++ measurements on specialized files. Checks/Nonempty.js builds the seed and exports the growth reader from Fixed50.wl. Checks/Nonempty.cpp computes each head contraction up to the stated horizon. See Evidence/Nonempty.txt. The check compares the entire raw word, filtered output, first commit, first flat step and unique eleven-bit occurrence within the replay. It does not evaluate the structural observer, rerun Wolfram Language or add declarations to the checked export.


## Progressive output and progress under free reduction

The progressive theorem and corollary are unnumbered to preserve all fifteen result numbers. The seven roots above and their export are unchanged.

|Claim|Scope and evidence|
|---|---|
|§9, E, data rule|Paper reduction to the long decisions and open writer calculations. Checks/Decision.js checks the return and probe for both exit parities. Checks/Progressive.js regenerates all 94 projections independently and checks the joins. The separate Lean file Frontier.lean checks separation and coverage on its transcribed table. Executable generation of expected is a runtime comparison.|
|E, termination|The eleven-bit theorem of B on deterministic files. The full window is available by the first winning writer. Frontier.disjoint only separates suffixes.|
|Producer and converse|Paper construction on a left-extending work tape. StreamCheck.Guard.oneBit proves a guard calculation in its own model. Frontier.cuts assumes increasing cut dates, prefix monotonicity and equality at the cuts. Neither proves compilation of every producer into the historical tree.|
|C.3, repetitions|The existing extension supplies a finite path. Positivity uses the new paper reserve argument. Reserve.before and after transport a given step inside explicit contexts. Schedules.realize assumes suitable positive pieces. The combined physical theorem is outside the export.|
|C.6, cofinal chains|Deduction from attainability and persistence. Robust.tail, Contracts.finiteDepth and Contracts.output are independent conditional results. Cofinality of one path supplies no common deadline.|
|C.6, counted segments|Rounds.factor checks the recursive outer and develop functions on its own S syntax. Residual orders, application to the paper's views and counts in turns are paper deductions.|
|Experimental scope|The four complete nonempty C++ traces above are measurements. Extensions/Progressive/Traces.json contains predictions from finite identities. A distinct comparison on the repetitive example covered 12 million literal steps before its first emission.|
|Outside the claim|General alphabet transport and global state minimization. Neither unconstrained progress nor a recovery algorithm for free parity histories is inferred.|
|§12, physical stream events|The five Stream-*.txt receipts record literal head steps on small files. CheckWindows.py recomputes local decisions at saved endpoints. Absence of other events is tested by scanning every step in StreamReplay.cpp. These five traces do not run the common interpreter. The pair 01 has no complete physical replay in this archive.|
|C.6, local criterion|A conditional progress statement about tracked reference steps. No implication from arbitrary maximal rounds to this fairness hypothesis is assumed.|

## Common interpreter (§9 and Appendix E)

|Claim|Evidence and scope|
|---|---|
|E1. One channel for all producers|Sections 7 and 9 use one file. Appendix E gives the representation and cut induction. Extensions/Producer/Scan.txt specifies the guarded walks. No minimum claim.|
|E2. Completed readings|Fixed50.LiteralBoundary, first conjunct, Offset.Domain second component specializes at q=0 and the actual framed tape. The named source lemma CellStream.allTables is not a separate row in the export. The original seven roots alone do not supply the producer simulation. ArticleCentral.main supplies the graph of completed readings for the serialized producer.|
|E3. Progressive bits|Appendix E, 94 open writers plus Extensions/Common/Join.js with 188 return calculations. The cut induction and exclusion of data in the tail are paper proofs.|
|E4. Closure, persistence and universality|§§6–10 and E. Paper application to legal deterministic files, then effective buffering or iteration. Only the stream converse applies to arbitrary finite terms with infinitely many data events. No parity reading under arbitrary reduction.|
|E5. Implementation|Appendices D and E, Extensions/Producer. Check.js verifies the finite map against Compact.hex. Refinement.md supplies the domain argument. Full.py checks 60 suffixes. Test.js adds bounded prefixes and mutations. Joint.lean remains a conditional draft outside the export.|

|E6. Window span|Appendix E. Exact local horizon 53,738 on legal deterministic files at the prescribed decisions. Checks/Collision.js replays two seeds. Checks/Optimal.js checks recorded windows and open writer masks. Outside the export.|
|E7. Qualification|Three equality or complement comparisons suffice and are necessary in the specified open conjunction family. Not a lower bound for all Boolean readers.|
|D6. Event cost|Appendix D, successful restarts before event r imply an implementation-specific fourth-power lower bound, including on infinite runs. Paper result.|
|D7. Dense output|For fixed producer and input with positive lower output density, time to event r is Θ(r⁴). Appendix D gives the two bounds and a one-state witness. Paper result.|
|E8. Restrictions|Guards.js checks 246 intermediate restrictions and tests both bits locally. See Appendix E for the general phase argument. ArticleAfter.complete proves the post-loading invariant needed for the completed result.|


## The specified table

[The intermediate stream](Extensions/Reader/README.md) checks initialization, reverse search and a conditional three-reader proof. [The central stream](Extensions/Interpreter/README.md) discharges its three premises for one compiler, including the unbounded post-loading simulation. Neither certifies the exact timing of every progressive send. The small-tape observations in §12 concern separate examples on the same controller.
