# A finite copy penalty erases the guarded first-edge SAT response

Keep the disjoint formula round \(A\) exact on the six-copy physical XOR path. Give each disagreement in the fixed adjacent matching \(M\) a factor \(0<\eta\le1\). At every original fixed compiler strength and every legal private-edge order, the first parity favors **zero on both SAT promises** when the printed initial calibration run is long. In particular no fixed positive copy penalty preserves the hard matching's additive \(1/4\) decision margin on this family. Even a penalty with \(\log(1/\eta)=o(m)\) has the same failure. An exponentially small penalty suffices, with constants depending on the original strength. [Hard matching construction](two-rounds-of-observations-on-the-physical-xor-path.md) · [Exact transfer checker](../experiments/soft_matching_first_path_parity.py)

Use \(m=32r\) old clauses, \(t=2m+r\) guarded clauses and \(k=42t\) physical edges, with 24 outputs per edge. The first \(r\) clauses are \((y,y,y)\). The switch occurrence chain follows the printed list and its three slots in order. The first path parity is \(v_{11}\), one of the three equal \(v\)-copies of the first singleton syndrome. On the hard evidence it equals \(1-y\). Write \(q_b\) for the odd-over-even odds in homogeneous selector chart \(b\), and \(0<q_-=\min_b q_b\le q_+=\max_bq_b\le2^{-89}\). Set \(\alpha=2^{29}q_+\le2^{-60}\). For \(r\ge2\) the actual soft physical law satisfies
\[
 \frac{1}{1+(342/341)^{27a}\eta^{-3}}
 \ \le\ \Pr_\eta(v_{11}=1\mid A)\
 \le\ \frac{\alpha}{1-\alpha}+2^{29}q_-^{-19}\eta^{-1}\alpha^{r-1}.       \tag{1}
\]
Here \(a\) is the original number of private repetitions. The bound is uniform in the old formula, including every compatible exterior parity word on the guarded side of the calibration run. The upper bound retains a small constant as \(r\) grows. The positive lower bound holds for each fixed penalty.

## Local physical comparison at every original strength

For a *complete* parity word \(z\) write its unnormalized physical mass in chart \(b\) as \(H_b(z)D_b(z)\). The homogeneous all-closed factor is \(H_b(z)=C_bq_b^{|z|}\), since complementing all 24 preferred outputs at an edge preserves their parity. Parent bits keep the same product reference law after fixing any edge parities. The correction \(D_b(z)\) sums positive families of mutually compatible connected sets of minority selectors and opened spacers. A set with \(j\) selectors and \(l\) spacers has activity at most \(\lambda^j\theta^l\). The original physical body penalty is \(\lambda\le2^{-96}\), and \(a\theta<1/(700\cdot1024J)\). The single-edge host has weighted closed-neighborhood rate \(\zeta<1/64\). [Parity-conditioned physical expansion](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table) · [Incidence constants](sampling-disjoint-tables-of-physical-path-parities.md#dependencies-at-arbitrary-separation)

If \(z,z'\) differ on \(d\) edges, let \(U\) collect the selectors and spacers directly touching their 24-copy work groups. Each changed edge adds at most 120 selectors and \(1008a\) spacers. In the sum forbidding all components meeting \(U\), the retained normalized weights agree for \(z,z'\). An untouched edge has its homogeneous parity factor even conditional on its two parents, so the remaining component integrals use identical parent priors and unchanged work tables. The majority convention also agrees. Deleting components preserves the majority chart, including a fixed tie choice. For any fixed outside family, bound the sum over deleted components by the product of \(1+w(C)\) over all choices meeting \(U\), where \(w(C)\) denotes their individual activity. The sum of activities of all connected sets containing a given \(v\) is at most \(r_v/(1-4\zeta)\), with \(r_v=\lambda\) or \(\theta\). This follows by summing plane rooted tree shapes with the closed-neighborhood rate. Hence
\[
 |\log D_b(z)-\log D_b(z')|
 \le \frac{d(120\lambda+1008a\theta)}{1-4\zeta}<d/500 .                  \tag{2}
\]
This argument applies directly to the canonical chart, because removing each touching component yields an allowed outside family. [Rooted activity estimate](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths)

In particular, compare two sets of fillings of \(j\) complete calibration clauses with the same exterior parity word, multiplying by all their soft penalties. All pairs of interior words differ in at most \(42j\) edge parities. The ratio of their physical masses in a chart is bounded above by their reference ratio times \(\exp(42j/500)<2^j\). Exterior weights cancel, whatever restrictions or dependence they carry. The estimate can be summed over exteriors and charts.

## The calibration transfer at finite penalty

Use labels \(1,2,4\) for singleton syndromes, \(3,5,6\) for pairs and \(7\) for the triple. Each label has three equal \(v\)-bits and three individual \(c\)-bits. The four hard local odd checks use disjoint \(c\)'s on label triples
\[
                  (3,5,6),\quad (1,6,7),\quad (2,5,7),\quad (4,3,7).
\]
Two hard binary links within the calibration clause link distinct \(c\)'s of singleton labels \(1,2\) and \(2,4\). The incoming \(c\) at label 1 and outgoing \(c\) at label 4 are distinct from the checked copies. Each unused \(c\) is free. At a junction between successive calibration clauses the two boundary \(c\)'s have a common hard value \(h_i\). At the far end use the calibration side of the signed link to the first guard. It is determined by the exterior. The first clause's incoming copy is free.

At odds \(q\), a filling with \(l\) odd edges and \(d\) disagreeing matching pairs has weight \(q^l\eta^d\) in common units. Let \(T_{ab}\) sum these weights for one clause with incoming \(a\) and outgoing \(b\). Let \(L_{eb}\) sum the first clause with first \(v\)-bit \(e\) and outgoing \(b\). The number of possible fillings in each table is at most \(2^{28}\), since the seven triple values and 21 check copies determine the word.

Both \(T_{00}\) and \(L_{00}\) contain the following three fillings.

| Odd edges | Disagreements | Filling |
|---:|---:|---|
| 18 | 0 | All six copies of each pair label are one. The other labels are zero. This encodes three true switch literals. |
| 7 | 1 | Set only triple-label \(v\)'s to one. Supply the three checks containing label 7 from its three \(c\)'s, and supply the other odd check from a single \(c\). |
| 4 | 4 | Set all \(v\)'s to zero. Give each odd check exactly one one, with every other \(c\) zero. |

Every filling counted by \(L_{10},L_{11},T_{10}\) or \(T_{11}\) costs **at least one more odd edge** than one of these three fillings using no more disagreements. With zero disagreements all copies agree on their labels. The two internal links identify the three singleton labels. In a permitted bad case they are all one, so all three literal truths are zero and the odd checks force all seven syndrome labels to one. Opposite boundaries with zero disagreements are impossible.

For one to three disagreements, all-zero \(v\)'s would need at least four disagreements on the four disjoint odd checks. Thus there are at least three odd \(v\)-bits and four odd \(c\)'s. A fixed one on either boundary adds another odd \(c\) outside those four checks. The remaining case is \(L_{10}\). Equality in the lower count of seven would place all three odd \(v\)'s at the first singleton and all four odd \(c\)'s in the odd checks. Only one of those checks reads this singleton, so at most one odd \(c\) agrees with an odd \(v\). The mismatch count is then at least \(3+4-2=5\). For four or more disagreements the four checked ones are compulsory. A bad boundary one adds a fifth odd edge, or the required first \(v=1\) adds three. These cases prove the claimed comparison for every positive \(\eta\le1\).

It follows that \(L_{10}/L_{00},L_{11}/L_{00},T_{10}/T_{00},T_{11}/T_{00}\) are each at most \(2^{28}q\). To close a run against a far boundary fixed to one, \(T_{01}\ge q^{19}\eta\). Start with the first good filling in the table and flip just its outgoing \(c\), which is fixed to one on this cut. Also \(T_{11}\le2^{28}\).

## First boundary zero and the sector masses

On the event \(v_{11}=1\), let \(j\) be the first index with \(h_j=0\), including the far boundary in this search. When \(j=1\), compare the initial filling \(L_{10}\) with \(L_{00}\). For \(2\le j\le r\), at that same fixed exterior the reference ratio of the bad prefix to the prefix with first bit and all junctions zero is
\[
        \frac{L_{11}T_{11}^{\,j-2}T_{10}}{L_{00}T_{00}^{\,j-1}}.
\]
Both sets obey every crossing hard check. Formula (2) and the four local ratios bound the physical mass of such a prefix by \(\alpha^j\) times the comparison mass. If all \(r\) boundary bits are one, compare with zero junctions up to \(r-1\) and preserve the final one. The reference denominator then ends with \(T_{01}\). The resulting physical ratio is at most \(2^{29}q_-^{-19}\eta^{-1}\alpha^{r-1}\). Each comparison mass is part of the total allowed physical mass. Summing the disjoint cases gives the upper bound (1).

For the lower bound, flip one named individual output on each of the three physical edges giving the first coordinate's \(v\)-copies. This pairs the two first-bit sectors bijectively and preserves \(A\). At most three soft mismatches change. At fixed values of every other microscopic variable, each changed output touches at most \(9a\) private controls. Its individual factor ratios lie between \(341/342\) and \(342/341\). The mass of sector one is therefore at least \((341/342)^{27a}\eta^3\) times sector zero, which proves the left side of (1). [Microscopic toggle price](acceptance-and-second-moment-of-microscopic-xor-flips.md)

## Connected instances and the penalty scale

Take \(g=4r\) cells. In cell \(i\) put all eight signed corners on three distinct sites \(x_i,x_{i+1},z_i\). Every old word violates exactly one of its eight clauses, so the connected \(m=8g=32r\) formula has loss \(m/8\) and is on the NO promise. Each old site occurs at most 16 times. Replacing the corner false at the all-zero assignment by a duplicate of another corner gives a YES formula on the same scopes and at the same length. Divisibility and row identities are part of the construction.

There is a literal one-break comparison on either instance. Use \(y=1\) on the calibration run and \(y=0\) on the guarded suffix, with each suffix helper zero. Every clause in both sections is satisfied locally. Use the hard six-copy encoding inside each section. The sole failed signed check connects the last calibration singleton to the first negative switch occurrence. Flip just its calibration-side \(c\) from zero to one. All tables in \(A\) now hold, exactly one soft pair disagrees, the first parity is zero, and there are \(18t+1\) odd edges. With a hard common switch, the best \(y=0\) word has \(18t+24r\) odd edges. The prefix sums include every other compatible filling when bounding the actual first-sector odds.

For either promise at fixed \(\eta>0\), the limsup of the one probability is at most \(\alpha/(1-\alpha)<2^{-59}\). More generally this holds if \(\eta^{-1}\alpha^{r-1}\to0\). A NO first parity bounded away from that floor requires an exponentially small penalty in \(r\). Conversely a compatible hard word has free physical probability at least \((q_-/4)^k\), since each reference bit probability is at least \(q_-/2\) and the global unnormalized comparison costs less than \(2^{k/200}\) on normalization. The soft and hard laws agree conditionally on \(M\), so their total variation distance equals the soft mass of a mismatch, bounded by \(\eta(4/q_-)^k\). Thus \(\eta\le(q_-/8)^k\) gives distance at most \(2^{-k}\), preserving the original hard readout on both promises. At \(\eta=1\) only the disjoint round remains. At \(\eta=0\) the hard bit reads SAT. The existence of an efficient quantum estimator under the hard evidence remains the external algorithmic question. [Hard response and free matching controls](two-rounds-of-observations-on-the-physical-xor-path.md)

The checker enumerates all 4,194,304 local fillings, tests each mismatch budget through 21, and independently factors 32 exact table sums. At \(q=1/1024,\eta=q^{32}\), one calibration clause with right bit one has first-one probability above \(0.99\), while four clauses give approximately \(9.58808\cdot10^{-94}\) at either right bit in the reference. It also checks 56 actual signed-check words with one break on the connected divisible YES and NO fixtures. [Reproducer](../experiments/soft_matching_first_path_parity.py)
