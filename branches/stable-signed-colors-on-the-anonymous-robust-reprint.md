# Stable signed colors on the anonymous side-thirteen reprint

There are connected, growing YES and far NO sources whose **complete anonymous printed CNFs have equal color multiplicities at every round of one-dimensional Weisfeiler–Leman refinement**. This holds for both the 19-clause and the 25-clause private printer, at the original \(t=2^{-256}\). Their mean failed-clause fractions differ by more than \(4.5960\cdot10^{-8}\). The required additive tolerance is \(2^{-26}\), whose double is less than \(2.981\cdot10^{-8}\). Consequently any estimator receiving only the stable colors, their multiplicities and their histories has worst-input success at most \(1/2\) on these pairs, even with unlimited computation and random readout. [Anonymous energy and its SAT reduction](the-unconditioned-energy-of-an-unordered-robust-reprint.md)

The inputs use an explicit proper fifteen-color routing of the **single** compiler reference graph. All other wires use the usual greedy routing, and every ordinary clause uses the original physical anchor and private rows. The side-thirteen theorem allows every proper routing. On the narrower family that prescribes lexicographic edge order even for the reference, we prove agreement through round three on a growing opposite pair. The stable-color question under that extra restriction stays open. [Numbered routing theorem](numbered-decoder-loss-on-the-side-thirteen-lift.md)

## What is visible after printing

Give each variable its two literal vertices and a complement edge. Join each clause vertex to its three literal vertices. Initialize with the two public roles, clause and literal. Use a single color dictionary on the disjoint union of the two received graphs. A new color consists of the old color and the multiset of neighboring colors. Permuting names, clauses and literals, or consistently complementing a name, transports every color. The argument also works if the two anchor signs receive separate corresponding colors at initialization.

One ordered base group contains three raw twin fibers, four even twin addresses, and an arbitrary parity charge at each address. Reprinting a parity equation supplies four ordinary clauses, one for each forbidden corner. Thus each group has sixteen private blocks. Partition the sixteen copies of each private literal or clause **by its precise position in the native block**. At each of the three ports, each of the four raw literal vertices (two twin choices times two signs) meets four copies of every local clause occurrence touching that port. Indeed two even addresses select each twin and two forbidden corners at each address use each sign. A raw literal has one complement neighbor in its own four-element cell. Each of the two anchor literals has its one complement neighbor and sees all sixteen copies of each corresponding incident block occurrence. Within a block the neighbor lists are exactly those of the literal printer. This proves that the ordered three-fiber skeleton gives an equitable partition of the full native graph, with all its actual neighbor multiplicities, for **every** assignment of parity charges. The same holds when any equitable partition of the ordered skeleton is used first. [Literal block generator](../experiments/check_sat_loss_at_five_row_junctions.py) · [Weighted refinement](../experiments/stable_signed_colors_on_robust_reprints.py)

If two such skeletons have a common equitable partition with the same cell populations, the full colored histograms agree inductively. The common partition need not be the coarsest one. Its use in this proof supplies no extra names to the estimator.

## Ordering the original opposite covers

Take a power of two \(h\ge32\). Write \(i,j\) as \(\log_2 h\)-bit vectors. Use the original two-sheet construction with base row \((A_{i,\alpha},B_{j,\beta},C_\gamma)\) and negation indicators \((\beta,\gamma,\delta)\), where \(\delta=\alpha\mathbin{\oplus}(i\cdot j)\). On YES the second port shifts sheet by \(1\oplus\beta\oplus\gamma\). On NO only the third port of the single all-zero base row shifts sheet. The sources each have \(m=16h^2\) clauses. The YES assignment alternates with the sheets on the first two shores, making their literal values opposite. The base loss on any word is \(h^2+w u^\mathsf{T}H v\), with \(|w|\le1\), both vector norms at most \(\sqrt h\), and \(HH^\mathsf{T}=hI\). Each NO sheet changes one base row, giving total loss at least \(2(h^2-h\sqrt h-1)\ge3m/32\). Both covers are connected. On YES two rows with the same first two sites and different \(\gamma\) give a sheet-changing return. On NO the special first-to-third port traversal has a straight return on another row with the same two sites. [Original signed cover, Walsh calculation and word controls](ordinary-signed-covers-with-identical-junction-messages.md)

A clause with \(p\) positive literals uses \(p+2\) gates. The six module wires of a gate are \((0,x,0,y,z,z)\). The final gate has \(z=0\), so the clause takes \(6+2p=2w\) consecutive reference occurrences, with \(w=6-\beta-\gamma-\delta\). Exactly half the signs at each port are positive. Consequently \(G=7m/2\) and the reference has \(2G+2m=9m=(12h)^2\) occurrences. Its usual padded grid has side \(L=12h\), without a spare hub.

For each fixed \(j\), each sign triple occurs \(h\) times. Partition its \(8h\) base rows into twelve bins with total \(w\)-weight \(3h\) apiece. The following pairing specifies nine of the bins.

| Five-weight signs | Four-weight signs |
| --- | --- |
| \(100\) | \(101\) |
| \(010\) | \(011\) |
| \(001\) | \(110\) |

For each line make two bins, each containing \(h/2\) rows from the left and \(h/8\) from the right. Put the other \(3h/4\) rows on the right in one bin. Use two bins of \(h/2\) weight-six rows \(000\) and one bin of all \(h\) weight-three rows \(111\). Divide the rows within each sign type in increasing \(i\) order. At \(j=0\), exchange the special all-zero row with two rows from the weight-three bin. The exchange preserves both bin weights. It leaves the special row as the only \(C_0\) occurrence in its new bin. Within every bin a fixed \(B_{j,\beta}\) sees a single \(\gamma\), including after the exchange, since the exchanged rows have different \(\beta\). Thus every named base site has a constant sheet shift on its occurrences in each bin, separately on both promises.

Use the bins in the same order on the two inputs. For each bin emit all sheet-zero clauses and then all sheet-one clauses in the same base-row order. Each half-bin occupies exactly \(6h=L/2\) reference indices, so the two copies of every reference attachment differ by the half-row translation \(T(x,y)=(x,y+L/2)\) on the row-major grid. For a nonreference old wire, the two sheet copies encounter its base occurrences in exactly the same order. The constant-shift property prevents interleaving different subsequences within a bin. Positive-literal gates can repeat a wire inside one clause and retain their exact order. Every auxiliary wire belongs to one base clause on one sheet and has the identical ordered occurrences on its partner.

## Routing the common reference and counting its fixed seams

The four MGG forward maps have the forms \((x+2y+e,y)\) and \((x,y+2x+e)\), \(e\in\{0,1\}\). They commute with \(T\) modulo \(L\). Removing loops and combining parallel edges therefore preserves \(T\). Greedily process translation orbits of simple edges. An edge and its image are either disjoint or the same edge. Previous colors at translated vertices agree, and the endpoints of one edge forbid at most fourteen colors. Assigning the first unused color to the orbit gives a proper invariant fifteen-port routing by an ordinary greedy edge order.

On the two inputs use a common label for the following positions.

- Pair gate modules by base clause, gate within that clause and module within that gate. Pair nonreference hubs by base wire and exact occurrence or padding index. Every module keeps the ordered shore and internal coordinate.
- In the single reference grid identify positions related by \(T\). The colored hub links therefore carry the same coordinate at corresponding reference hubs. Each gate-to-reference attachment uses the same passive shore and meets a \(T\)-pair. Each gate-to-other-wire attachment joins the corresponding wire and occurrence index, with a possible sheet exchange.
- A merged fiber is labeled by the multiset of the module coordinates identified there. Each coordinate takes part in at most one identification. A reference edge joining \(v\) to \(Tv\) has one merged fiber over its seam label. Other reference edge orbits have two. Each gate or hub clean group is labeled by its module and its exact local ordered triple. A crossing group is labeled by its gate and its crossing address.

At a fiber within one module the incident clean-group list is identical on both sheets. At a merged fiber it is the union of the lists at the identified coordinates, including both lists at a fixed reference seam. A gate crossing adds exactly its prescribed group at its active coordinate. Conversely each group receives its actual ordered triple of fiber labels. This verifies equitability in both directions. Cell sizes match in the two prints, including the singleton seams. Multiplying fiber populations by four, group-position populations by sixteen, and keeping one copy of each physical anchor sign gives the common full partition proved above. The routing and clause order are polynomial-time constructions.

Write \(B\) for the total padded hubs and \(s=496G+624B\). The matched wire lists give equal \(B,G,s\). Each final CNF has \(N=4as\) clauses for \(a=19\) or \(25\), with \(s\le39920m\). The published positive thermal comparison, valid on these routings, gives
\[
 e_{\rm NO}-e_{\rm YES}\ \ge\
 \frac{(3/16-2/497)m}{N}-\frac{2^{-123}}{76}-8192\,2^{-256}
 >4.5960\cdot10^{-8}>2\cdot2^{-26}.
\]
All-private and raw fluctuations are already included. Since the two admissible estimation intervals are disjoint and the color-based output has the same law on both inputs, the two success probabilities sum to at most one. This excludes the proposed signed color readout on the NP gap construction. The anonymous signed clauses themselves contain further information. No unrestricted lower bound or implication from \(P=\mathrm{BQP}\) follows. [Positive wire comparison](positive-wire-contraction-for-the-unpinned-robust-row-mean.md) · [Printed energy margin](the-unconditioned-energy-of-an-unordered-robust-reprint.md)

## What the default greedy compiler reveals

On the matched 16-clause fixtures the **old** graphs have identical stable multiplicities in three colors, with minimum losses zero and two. Their full default prints first separate at round three. Using jointly sorted signatures starting from literal 0 and clause 1, bare color 29 has populations 26,624 and 26,720. Decorated color 34 has 1,745,856 and 1,745,920. The class counts in the first three joint rounds are \(12,30,75\) and \(13,40,97\), respectively.

At stability the two inputs share no colors on either printer. The following gives **all** stable multiplicities. In each column and on each input, exactly the stated number of distinct colors has the indicated population, with zero representatives on the other input.

| Population | 19-clause printer | 25-clause printer |
| ---: | ---: | ---: |
| 2 | 1 | 1 |
| 4 | 18,874 | 18,874 |
| 16 | 1,007,400 | 1,007,400 |
| 32 | 671,600 | 1,074,560 |
| 64 | 67,160 | 67,160 |

Thus even on this distinguishable pair, retaining only the unlabelled list of stable cell sizes loses the distinction. For a general check on the disjointness, two connected components of equal size sharing a stable color must share every stable color. Along any inter-color edge, neighbor-count balance fixes the ratio of the two cell sizes. Connectedness and equal component sizes then force the same full histogram.

On the growing batched pair **under the default reference coloring**, both third-round probes agree. To see this, let \(d\) count base-group incidences at a particular fiber. Round-one raw colors depend on \(d\). Round-two colors of private clauses touching a raw fiber depend only on that one raw port's degree, its position and the common global anchor counts, because each printed clause contains at most one raw literal. Through round three, a raw fiber's color is thus determined by its shore and \(d\), and each private vertex's color is determined by its block position and its ordered triple of raw degrees together with the common anchor data. These data also suffice to update both anchors.

In a gate module the two used active coordinates have degree five, the passive attachment has degree sixteen, and every other degree is four. A hub coordinate has degree twelve, twenty-four on a hub seam, or sixteen at a gate attachment. The multiset of complete ordered passive-shore paths determines all hub masks and attachments, including padding, for deterministic default coloring by grid side. The gate and crossing profiles are fixed by \(G\). The paired presentations have the same passive paths with multiplicity even if the reference coloring fails to respect translation. This proves equality of the actual degree inventories and third-round multiplicities. In a joint dictionary for the small fixtures and the \(h=32\) growing pair, the bare small-fixture distinguishing color has **zero** representatives on either growing input. The decorated one has exactly 1,668,797,088 on each. A default reference coloring can carry different information at larger radii.

## An input-only readout of the larger pair

Joint ordered-pair refinement distinguishes these same inputs in logarithmically many rounds. A deterministic decoder also recovers the old signed clauses from unsigned scopes and obtains a thermal interval with checkable width. [Signed formula inverse](reading-the-old-signed-formula-from-unsigned-robust-clauses.md) · [Ordered-pair readout](ordered-pair-colors-read-the-anonymous-cover-energy.md)

## Reproduction

~~~sh
python3.13 -B experiments/check_stable_signed_colors_on_robust_reprints.py
python3.13 -B experiments/check_unordered_robust_reprint_energy.py
python3.13 -B experiments/check_robust_matching_repairs_on_four_row_lifts.py
~~~

The first command builds the integer partition-refinement checker with a C++17 compiler. It compares every synchronous histogram with directly expanded and scrambled signed graphs on 18,304 literal clauses across 163 rounds. It runs exact stable refinement on both default fixtures and on a folded-reference pair. For the latter it also checks each individual fiber's neighbor counts against the proposed partition, covering 8,154 fiber labels and 29,184 ordered group labels. On the growing promise inputs it checks all 172,032 and 688,128 paired gate-module attachments at orders 32 and 64. At order 32 every one of the 587,520 reference edges has the correct translated color, with 384 fixed edges. The two actual layout sizes give separation bounds above \(1.11\cdot10^{-7}\) for both printers. These last checks use the compiler's gate and wire inventories and the analytic thermal bounds. [Executable checks](../experiments/check_stable_signed_colors_on_robust_reprints.py) · [Stable class counter](../experiments/stable_native_color_multiplicities.cpp)
