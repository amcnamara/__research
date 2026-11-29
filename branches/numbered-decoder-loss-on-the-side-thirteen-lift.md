# Numbered decoder loss on the side-thirteen lift

For a finite ternary formula \(F\), let \(V_F(x)\) count failed source clauses. The side-thirteen printer produces \(G\) gates, \(B\) wire hubs and \(496G+624B\) signed rows. Let \(H(w)\) count printed rows with even true-literal parity on the raw assignment \(w\). Lean 4.19.0 checks the following statements on the integer site names of those rows.

| Declaration in namespace \(\mathtt{RobustLift}\) | Quantifiers and conclusion |
| --- | --- |
| \(\mathtt{decoder\_loss}\) | For every \(F\), routing and raw \(w\), the MGG Poincaré bound gives \(2V_F(\mathrm{dec}(w))\le H(w)-4G\). |
| \(\mathtt{encoder\_attains}\) | For every \(F\), routing, old assignment \(x\) and choice of reference bit \(r\), \(H(\mathrm{enc}(x,r))=4G+2V_F(x)\). |
| \(\mathtt{decoder\_recovers\_every\_source\_literal}\) | At every site occurring in any of the three positions of any source clause, \(\mathrm{dec}(\mathrm{enc}(x,r))=x\). |
| \(\mathtt{printed\_length}\) | The row count is exactly \(496G+624B\). |

In particular, minimizing the excess \(H-4G\) over words decoding to a specified source assignment gives twice its old loss. This certifies the reduction used by the unconditioned random-row readout. Implementing that readout with the required accuracy on general signed inputs remains the algorithmic obligation. [Decoder and row count](../lean/RobustDecoder.lean) · [Attaining encoder](../lean/RobustEncoder.lean) · [Original reduction](exact-matching-repair-loss-on-synchronized-four-row-lifts.md) · [Downstream random-row decision](the-precision-of-a-random-row-on-the-robust-parity-reprint.md)

## Local checks and global accounting

The default Python signing is \(\mathtt{signed\_rows()}\), with raw zero as its supplied ordinary word. Lean uses the same four even addresses in the same order, the same sign-vector choices and the same one-based site names. An XOR cancellation proves the exact discrepancy for each numbered row. Thirty certificates on the actual 80 side-five clean rows show that a zero-loss gate module has one common twin difference and one high bit per shore. The four crossing quartets give a baseline of four errors. A wrong Boolean gate whose six attachments agree with the rounded wires costs at least two more. Solving the first three high equations by the printer's highest-pivot rule gives equality at every truth word, including the wrong ones. [Signed parity calculation](../lean/RobustQuartet.lean) · [Local XOR certificates](../lean/RobustModules.lean) · [Gate bound and section](../lean/RobustGate.lean)

Each side-thirteen hub has 39 twin fibers and 156 clean quartets. A mixed hub contains a fiber with slope opposite to fiber zero. For each possible opposite fiber the checker constructs eleven intermediate fibers on a spare shore. Each intermediate lies in a clean triple with zero and one with the opposite fiber. At least one such triple is mixed and costs two errors. The collections of triples for different intermediates are disjoint. This proves 22 errors per mixed hub. Each of the six occurrences at every gate has its own occupied hub vertex. Square padding, first-occurrence wire order and distinct placements are proved for arbitrary formula size. [Mixed-hub certificate](../lean/RobustHub.lean) · [Literal-to-gate program](../lean/RobustProgram.lean) · [Incidence and square padding](../lean/RobustIncidence.lean)

The sole spectral parameter is \(\mathtt{MGGGap}\). For each positive side \(\ell\), put \(n=\ell^2\), with \(a,b,f\) vertices labeled \(-1,+1,0\). Its exact integer form is
\[
12\,[4ab+(a+b)f]\ \le\ 13n\,\mathcal E .
\]
Here \(\mathcal E\) is the sum of squared label differences over the undirected multiedges of the eight explicit shears. Lean charges a mixed–uniform edge to its mixed endpoint and an opposite-uniform edge to its negative endpoint. Loops contribute zero. The numerator in brackets is \(n\) times the centered squared norm. The AFP theorem of Emin Karayel for this graph bounds the normalized nontrivial eigenvalue by \(5\sqrt2/8\). The unnormalized gap is at least \(8-5\sqrt2>12/13\), since \(92^2-50\cdot13^2=14\). The Lean declaration takes this Poincaré inequality as an argument. [Explicit hypothesis and rounding proof](../lean/RobustWire.lean) · [Isabelle graph definition and spectral proof](https://devel.isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

Adjacent uniform hubs agree through a common numbered fiber. Thus \(\mathcal E\le8f\), and the centered squared norm is at least \(2\min(a,b)\). The checked consequence \(3\min(a,b)\le13f\) bounds the hubs that are mixed or vote against their wire majority. Their total charge pays twice the number of affected gate occurrences. At all remaining gates a Boolean mistake pays for itself. Summing over the distinct clause programs gives the result on every raw word. The encoder sets each hub high bit to zero and uses the computed gate high bits on the two nonattachment shores. All identified cells receive consistent twins. Both equality and recovery use finite arithmetic alone. [Global composition](../lean/RobustDecoder.lean) · [Numbered section and round trip](../lean/RobustEncoder.lean)

## Correspondence with the integer printer

Gate addresses begin at \(90g+15m+i\). A wire's hubs follow all gate addresses and all earlier wires' padded hub blocks. Each edge color selects one of the first six coordinates on its shore. Gate occurrences attach at coordinate 4 of their passive shore to coordinate 12 of their own hub on the same shore. Lean glues all eight oriented arcs and compacts the surviving original integer addresses. The theorem applies to all fifteen-color routings. For the Python greedy proper coloring, the two raw locations for any nonloop merge appear in no other distinct merge. Hence assigning each destination its lower endpoint's original name gives exactly the same quotient. Repeated arcs and loops preserve it. Lean checks this equivalence and proves that distinct surviving classes have distinct original integer addresses. Local auxiliary wire names use the clause and literal position. Their equality pattern and order of first use agree with Python's sequential fresh integers. [Full wiring](../lean/RobustWiring.lean) · [Direct assignments](../lean/RobustRouting.lean) · [Precompaction injectivity](../lean/RobustNumbering.lean) · [Python compiler](../experiments/robust_matching_repairs_on_four_row_lifts.py)

## Reproduction

Run from the repository root with the toolchain in \(\mathtt{lean/lean\text{-}toolchain}\).

~~~sh
python3 experiments/check_lean_robust_decoder.py
~~~

Lean 4.19.0 at commit 6caaee842e94 reports exactly \(\mathtt{[propext,\ Quot.sound]}\) for all six audited declarations, including precompaction injectivity and direct edge equivalence. The spectral inequality is a theorem parameter of the decoder. The command builds the proof modules from source at trust level zero, invokes \(\mathtt{\#print\ axioms}\), and streams the literal checks from an independent Lean rendering into the comparison with Python. The executable accepts an explicit Lean binary via \(\mathtt{--lean}\). The four fixtures include reordered and nonconsecutive site names, both literal polarities, and all eight forbidden corners on three sites. Each source assignment and both reference bits are compared on every compact twin. The damaged-word probes change individual twins, sparse sets and whole parts of the reference wire. [Executable comparison](../experiments/check_lean_robust_decoder.py) · [Lean replay](../lean/RobustReplay.lean)

| Source | Gates | Hubs | Compact fibers | Signed rows |
| --- | ---: | ---: | ---: | ---: |
| One all-negative clause | 2 | 16 | 770 | 10,976 |
| One reordered positive clause | 5 | 44 | 2,068 | 29,936 |
| Two mixed clauses on sites 2, 5 and 7 | 7 | 57 | 2,709 | 39,040 |
| All eight three-site corners | 28 | 209 | 10,033 | 144,304 |

All 224,256 ordered signed triples, 64 complete attaining words and 24 damaged or boundary words matched. The replay checked 12,714 hub locations against the direct edge writes. On the first input it also compared all 804 gate and hub positions against the uncached formal roster. On the last input every old word loses one clause and every encoded word has \(114=4\cdot28+2\) parity errors.

The signed anonymous extension recovers the numbered guarantees for witnesses in the received physical names. Its phase calibration and two majority choices use the rounded-loss theorem on arbitrary damaged words. [Anonymous assignment maps](attaining-and-rounding-words-in-the-received-robust-names.md)
