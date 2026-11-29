# Local parity information on every high-girth Pauli socket print

Consider the public thirty-five-qubit regular SAT reduction on a structurally successful output. Let \(g\) be an integer such that the final bipartite graph of stars and exterior clones has no cycle of length at most \(g\). Its certified \(g\) grows logarithmically in the source size. Write \(j=\lfloor g/4\rfloor\). On either promise, every nonempty zero-boundary collection of ordinary rows contains at least \(4\cdot3^j-2\) rows. On either microscopic printer, the shortest scalar parity contradiction using the declared masks is **exactly four times** its shortest ordinary counterpart. Use infinity if the signed system is consistent. These conclusions depend on the returned graph and hold under arbitrary legal repairs achieving its girth. [Regular lift and accepted girth](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md) · [Exact mask and graph controls](../experiments/check_girth_and_protected_parity_sums_on_pauli_sockets.py)

## Small boundary on the actual two shores

Select \(t\) ordinary rows. Let \(p,u\) count pivot and exterior names with an odd number of selected occurrences. Each row has one pivot and two exterior names. Retain its two edges in the star/exterior graph. If the resulting graph has \(a\) pivots, \(b\) exterior names and \(e\) edges, then
\[
 e=2t,\qquad 2a\le t+p,\qquad 2b\le 2t+u.
\]
Each port has its own edge because the sixty exteriors of a star are distinct. If the ternary XOR boundary has size \(p+u\le \rho t\) for \(0\le\rho<1\), the excess \(e-a-b\) is at least \((1-\rho)t/2\). Delete degree-zero and degree-one vertices until the two-core remains. Deletions preserve or increase this excess. In the core let \(a',b',e'\) be the two vertex counts and edge count. Both sides have minimum degree two, hence \(b'\le e'/2\). Consequently
\[
 \left(\frac{e'}{a'}-1\right)\left(\frac{e'}{b'}-1\right)
 =1+\frac{e'(e'-a'-b')}{a'b'}\ge \frac{3-\rho}{1+\rho}.
\]

Choose a uniform directed core edge ending at a pivot. Take \(2j\) further nonbacktracking steps, choosing uniformly among continuations. The edge remains uniform at every step in its current orientation. For one shore with degrees \(d_i\) and mean \(\bar d\), the expected entropy per step is \(\sum_i d_i\log(d_i-1)/\sum_i d_i\ge\log(\bar d-1)\). This follows by convexity of \(d\log(d-1)\) on \(d\ge2\). For each fixed first edge, the final pivot determines the walk. A collision of distinct paths gives a cycle of length at most \(4j\); each path is itself simple by girth. The conditional path entropy is therefore at most \(\log a'\). Taking expectations and exponentiating proves
\[
 t\ge\frac{2}{1+\rho}\left(\frac{3-\rho}{1+\rho}\right)^j .
\]
This applies the nonbacktracking entropy method to the two shore means separately. [Alon, Hoory and Linial, *The Moore bound for irregular graphs*](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf)

Put \(H=3^j\) and \(K=4(j+1)\). For \(\rho=1/K\), the ratio \((3-\rho)/(3(1+\rho))\ge1-1/[3(j+1)]\). Its \(j\)th power exceeds \(2/3\), and \(2/(1+\rho)\ge8/5\). It follows that **every nonempty set \(F\) of at most \(H\) rows has \(|F|<K|\partial F|\)**. For zero boundary, each selected pivot participates in at least two rows and has degree at least four, while every exterior has degree at least two. From one pivot, there are at least \(1+4(1+3+\cdots+3^{j-1})=2\cdot3^j-1\) distinct pivots through radius \(2j\). This gives the stronger zero-boundary bound above.

## The declared masks on the two microscopic printers

In a path unit let \(V_0,V_1\) be its two vertices, \(\ell\) the signed old truth bit and \(R\) the private right bit. Two masked equations are copies of \(V_0+V_1=\ell\) over \(\mathbb F_2\). Two are copies with \(R\) on the right. There is one helper singleton. In the decorated print the two extra mask equations both fix the decoration to \(1+V_0\). Each of the four closing masks reads \(A+V_3=1\), where \(A\) is the common anchor. The pad is absent. Literal signs, hidden gauges and position permutations transport each equation with its signed target. [Numbered protection masks](../experiments/public_pauli_labels_on_folded_sat_stars.py)

In any XOR sum eliminating the private bits, the singleton cannot occur, the two right-bit rows have even multiplicity, and the two decorations have even multiplicity. Their net signed contribution is zero. Eliminating the three successive path vertices forces the parities of the three old-literal edge selections and the closing selection all to agree. A block with odd selection contributes its old full equation and consumes at least four native masks. A block with even selection contributes zero. The anchor cancels within each individual block even if it is shared globally. Conversely, one old-literal row from each unit and one closing row lift any old equation with four masks. This proves the exact shortest-length identity. It concerns the declared parity readout. Feasibility for the OR-only clauses on YES has the original perfect witness. [Microscopic construction and native loss](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md#the-named-physical-observables)

The supported complete source has a conflict using at most 1,572 ordinary or 6,288 protected rows at every \(q\ge4\). On successful regular layouts of sufficient size, the girth bound precludes every contradiction of those sizes. A NO output meeting the verifier gap has no all-odd scalar solution. On either promise the optional verified minimum-width calibration also rules out a scalar solution. The all-odd fallback, where used, instead has an actual scalar word. [Complete-source contradiction](short-printed-parity-refutations-on-the-public-pauli-sat-gap.md) · [Width calibration and fallback conventions](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md)

The checker exhausted 32,760 selections in signed-socket controls, including 2,868 with positive excess certified by the boundary test and ten nonempty zero boundaries. It found the shortest sums on 32 signed and permuted native blocks by exact integer dynamic programming on 147,456 states. Odd cyclic covers of the Pauli square have shortest ordinary contradictions of 6, 18 and 30 rows, and native lengths of 24, 72 and 120 on both printers. Their valid width-35 Pauli tables use a two-qubit factor. These finite controls exercise the claimed identities at reduced degrees. [Executable checks](../experiments/check_girth_and_protected_parity_sums_on_pauli_sockets.py)
