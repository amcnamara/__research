# Drawing shared boundary pairs on defective guarded quartets

The guarded quartet cycle still admits an exact expected-polynomial-time draw of its full physical law when every second quartet duplicates a signed suffix. The algorithm draws the two shared bits of each defective quartet jointly. It gives deterministic fully polynomial relative approximations to the observation mass, observation probability, both switch probabilities and the probability of a specified microscopic atom. These results hold at every original fixed compiler strength and every legal order of the individual private letters.

For the same target, suppose a proposal draws the two bits independently conditional on previously completed pairs. It may use different biases at every pair and an arbitrary microscopic completion. A mixture with weights \(\omega_i\) has full relative second moment
\[
 C(P,Q)=\sum_x P(x)^2/Q(x) \ge
 \frac{(100/99)^{n/2}}{(\sum_i\sqrt{\omega_i})^2}.
 \tag{1}
\]
Here \(n\) counts quartets. In particular, giving independent fair boundary draws the exact target completion still costs exponentially on this connected YES family. The joint algorithm has \(C=1\). The general guarded SAT inference question remains open. [Original quartet family and physical sampler](sampling-the-guarded-quartet-physical-path.md)

## The four boundary weights

Use the registered \(8\mid n,\ n\ge8\) with indices starting at zero. At each \(i\) the four old clauses have the same positive head \(h_i\) and all four signed suffixes on \(z_i,z_{i+1}\) around the cycle, in order \(--,-+,+-,++\). At even \(i\), replace the first suffix \(--\) by \(+-\). The incidence scopes and the all-true-head witness survive. Guard each row \((h,b,c)\) by \((\neg y,h,d),(\neg d,b,c)\) and add \(r=n/8\) calibrators \((y,y,y)\). The \(g=8n+r\) guarded triples emit \(k=7g\) syndromes on the unsigned 24-copy XOR path. Each guarded triple emits a word of weight three if satisfied and seven if false. The singleton syndromes recover all decoded variables. Binary row reduction against the new printed observations in either path traversal recognizes the template, including redundant presentations. [Printed encoding](sat-from-affine-observations-on-the-physical-xor-path.md)

At homogeneous selector \(b\), let \(s_b\) denote the reference odd-edge probability, \(R=s_b/(1-s_b)\), \(e=R^4\) and \(A=(1+e)/2\). Write \(c\) for the number of false old suffixes at the given pair. After removing the common factor \(R^{24}\) from a quartet and summing its four private helpers and head, its two switch weights are
\[
 W_0(c)=32A^c,\qquad W_1(c)=16\big(A^c+e^c A^{4-c}\big).
 \tag{2}
\]
Indeed, at switch zero or at a true head each false suffix gives helper sum \(1+e\) and each true suffix gives two. At switch one and a false head these sums are \(2e\) and \(1+e\), respectively. An intact quartet has \(c=1\) for every boundary. In boundary order \(00,10,01,11\) the defective quartet has \(c_z=(1,1,2,0)\). With \(E_b\) the free homogeneous prefactor of the physical path, the four empty masses in its normalization are
\[
 E_{by}=E_b(1-s_b)^k R^{3g} e^{r(1-y)}
       W_y(1)^{n/2}\bigg[\sum_{z=0}^3 W_y(c_z)\bigg]^{n/2}.
 \tag{3}
\]
The defective pairs are disjoint and cover the shared sites. Under this reference their laws are independent, each proportional to its four weights in (2). Given all pairs, the quartets independently choose one of their 32 words with weight \(R^{|w|}\). The free physical parents have the same reference as at a fixed syndrome because complementing all 24 outputs preserves edge parity. Earlier boundary pins restrict their pair sums in (3). Once the boundaries are fixed, pinning a packet replaces its word sum by the weight of the specified word.

## Integrating the colors of open spacers

In the right-color elimination of the positive ring, let \(U_j\) be the left color of private letter \(j\). Fix the Boolean work and selectors in the closed-spacer law. The \(U_j\) are then independent. Their one-letter weights, up to normalization, are \((1,2,2)\) and \((342,682,682)\) at ordinary true and false controls, and \((1,1,1)\) and \((342,341,341)\) at true and false probes. Every color atom is at most \(2/5\). An opened link contributes \(1/3\) at a false control and imposes \(U_j-U_{j+1}=d_j\pmod 3\) at a true control. There is a single unit demand around the ring. [Physical bridge and endpoint factors](observing-the-parity-of-the-physical-xor-outputs.md)

If every link is opened and true, the demand is inconsistent. Otherwise the true opened links form disjoint paths. Given the first color of a path, each next required color has probability at most \(2/5\). A false link costs \(1/3\) regardless of the neighboring colors. Thus for every opened set \(T\)
\[
 0\le \mathbb E\prod_{j\in T} f_j \le (2/5)^{|T|}.
 \tag{4}
\]
To evaluate the left side exactly, sum over the three possible first colors on each path, multiplying the probabilities of the forced subsequent colors, and multiply the independent path factors and the false-link factors. This takes polynomial bit time even for a path running through the join of the last and first letters. The result divided by the right side is an exact rational coin.

## Marked host and physical correction

Enlarge the fixed-syndrome host on selectors and spacers. Join the edge zones of every packet and the zones of all packets which read the same independent root pair. For a marked component first draw the relevant pairs and the needed projections of their conditional packet words. Its activity is the reference average of the fixed-syndrome marked weight. At fixed syndrome the usual expansion is exact. Separated components now read disjoint independent root factors, disjoint packet interiors and disjoint physical reference parents. Hence their activities multiply after averaging. The same factorization holds under the pins used in (3). A single mark reads at most two packets, so a size-\(s\) activity can be enumerated in \(\exp(O(s))\operatorname{poly}(L)\) time for printed length \(L\).

A proposed component with \(S\) selectors and \(T\) opened spacers has envelope \(\lambda^{|S|}(2\theta/5)^{|T|}\), where \(\theta=3/(1024^{K+1}-1)\). To implement its exact birth test, draw the pairs, packet projections and relevant physical reference parents. Apply the fixed-syndrome isolated-selector ratio divided by \(\lambda^{|S|}\), rejecting beyond the selector cap. Draw the closed-spacer work at the required syndrome and use the normalized coin (4). This samples the activity divided by the proposed envelope with expected polynomial bit cost for every induced host and component size. [Selector comparison and exact chart choice](physical-xor-tables-with-the-parents-supplied.md)

A defective packet shares its independent pair with two intact neighbors. An intact packet reads two pairs which together occur in at most five packets. Therefore the two packets incident to a physical mark add at most ten packet neighborhoods, or 560 edge zones. One zone contains at most 120 selectors and \(1008a\) spacers. The weighted closed-neighborhood bound is
\[
 \zeta\le(1204+560\cdot120)\lambda+
 \tfrac25[8072+\max(2016,32J+1010+2/a)+560\cdot1008]a\theta
 <0.079802<1/8. \tag{5}
\]
For this path the equality strip gives \(J\ge3\) and the letter count gives \(D_0/a\ge63J/8+9/2\). Use the original \(D_0\kappa\le1/100,\) \(\theta<\kappa/1024,\) \(a>96\) and \(\lambda\le2^{-96}\). Each affine branch of the bracket divided by \(63J/8+9/2\) decreases for \(J\ge3\). At three the bracket is 574568 and the denominator is \(225/8\). [Strip and original incidence inventory](sampling-the-guarded-quartet-physical-path.md#marked-coefficients-and-their-neighborhoods)

With (5) the weighted insertion recursion and exact gas sampler apply under every required pin. Use the chart prefactors (3) in the vacancy-coin race. Choose the switch, then each defective pair among its four alternatives, then the 32-way packet words given all pairs. Each step compares at most 64 candidate and selector charts. Draw the chosen gas and retain its label when its selectors obey that chart's canonical majority convention. The ordinary cap comparison discards less than \(2^{-N}\) times the corresponding empty mass at every prefix. Indeed it holds at every fixed full reference syndrome and survives averaging over the compatible ones. The accepted label therefore has its exact physical law even for a rare earlier prefix, with polynomial expected cost. The final fixed-syndrome sampler restores all physical parents, work, selectors and native ternary colors. For relative counting, combine the chart enclosures with the same cap error. When \(\epsilon<4\cdot 2^{-N}\), direct Boolean enumeration and three-color contraction cost \(2^{O(N)}\), polynomial in inverse accuracy. Relative ratios of positive enclosures give the stated probabilities, with inconsistent atoms assigned zero. [Exact draw and bit-time bounds](physical-xor-tables-with-the-parents-supplied.md#exact-draws-within-one-chart) · [Complete fixed-syndrome draw](observing-the-parity-of-the-physical-xor-outputs.md)

## The cost of independent writes at the actual physical law

Fix a selector phase, switch and the values of all boundary pairs except one. Let \(D\) be the zones of the three quartets which read that pair, at most 168 edge zones. In a canonical chart, deletion of an occupied component preserves the majority constraint since it moves selectors toward the phase. Deletion is injective when the component is specified. Its occupancy probability is at most its activity. Summing the rooted plane-tree estimate \(r_v(4\zeta)^{s-1}\) over sizes \(s\) and roots in \(D\) bounds the probability that a mark lies in \(D\) by
\[
 \eta=\frac{168\cdot120\lambda+168\cdot1008a(2\theta/5)}{1-4\zeta}
 <0.034548<1/20. \tag{6}
\]
When \(D\) is vacant, every marked coefficient reads only packets unaffected by the pair. The normalized canonical gas partition restricted to vacancy is the same positive number for all four boundary choices. The unrestricted canonical gas partitions thus lie between this number and \(1/(1-\eta)\) times it. Only the defective packet changes the empty mass since the two neighboring intact packet sums are constant. This compares the four actual conditional weights at arbitrary fixed exteriors. [Rooted tree bound](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths)

Relative to \(W_y(1)\), the empty table in the order above is \((1,1,v,u)\). Equation (2) gives \(1.98\le u\le2.14\) and \(0.49\le v\le0.51\). For example the two ratios at switch zero are \(1/A,A\), and at switch one are \((1+A^4)/(A+eA^3), A^2(1+e^2)/(A+eA^3)\). Use \(R\le2^{-89},\ 0\le e\le1/1024\) and \(1/2\le A\le1025/2048\). By (6), each true probability is between \(0.95\) and \(1/0.95\) times its empty probability. Consequently its table satisfies
\[
 p_{00}\ge 1/5,\qquad p_{11}\ge2/5,\qquad
 p_{10}\le1/4,\qquad p_{01}\le1/8. \tag{7}
\]
Each bound is linear in the table and holds after conditioning on earlier complete pairs alone, by averaging over the other pairs, phase and switch.

The matrix with entries \(\sqrt{p_{ij}}\) has squared Frobenius norm one. Its determinant is at least \(\sqrt{2}/5-1/\sqrt{32}=3\sqrt{2}/40\). Its squared top singular value is therefore less than \(99/100\). Product laws have square-root vectors of the form \(a\otimes b\) with unit factors, so this bounds the squared Hellinger affinity to every product. Iterating conditional affinity over the \(n/2\) pairs bounds each component's boundary affinity by \((99/100)^{n/4}\). The order can be fixed by that component or chosen deterministically from the earlier emitted pairs. Condition on its own past when applying (7). For a mixture use \(\sqrt{\sum_i\omega_i q_i}\le\sum_i\sqrt{\omega_i q_i}\). Full completion can only decrease affinity, and Hölder gives \(C(P,Q)\ge(\sum_x\sqrt{P(x)Q(x)})^{-2}\). This proves (1).

The four bounds in (7) alone give a slightly larger exact base. Put \(s=p_{00}+p_{11}\ge5/8\). On \(1/5\le x\le s-2/5\) the minimum of \(x(s-x)\) occurs at an endpoint and is at least \(17/200\). Thus the determinant is at least \(d=\sqrt{17/200}-\sqrt{1/32}\). One may replace \(100/99\) in (1) by \(2/(1+\sqrt{1-4d^2})=1.01353\ldots\). The extremal table for (7) has \((p_{00},p_{01},p_{10},p_{11})=(1/5,1/8,1/4,17/40)\).

More generally let each component choose, from its public history, up to \(\ell\) exceptional pairs on which it may write a joint table. Use local affinity one at these writes. Divide each positive square-root transition weight by its local affinity to obtain a normalized path law. The global affinity is its expectation of the product of the local affinities. Every path contains at least \(n/2-\ell\) split writes, giving (1) with that exponent, including for a history-dependent exception budget bounded by \(\ell\) on every path. With polynomially many components and polynomial moment this requires \(n/2-\ell=O(\log n)\).

## Literal controls

The checker reconstructs 128 guarded words on the 455- and 910-edge codes under scrambled edge identifiers, reversed traversals and redundant observations. It checks 768 packet sums, 272 pinned masses and 5,460 literal color traces, including 340 wraparound runs. The three-edge dispersed microscopic control compares 72 marked coefficients at different root pins, forces their birth coins and scores 48 actual atoms across six complete draws. The original equal-histogram and reversible head-update controls also pass. [Executable checks](../experiments/check_paired_guarded_quartet_boundaries.py) · [Exact sampler](../experiments/guarded_quartet_physical_path.py) · [Color contraction](../experiments/contracting_open_xor_spacers.py)

A second control uses all 455 edge syndromes, 24 copies per edge, one common selector, physical parents pinned at zero, grouped private letters, \(a=180000\) and \(K=4\). Separate literal transfers retain the trit color and the shared bit. Alternating the defective and intact matrices around the cycle sums all helpers and work. Clamping all eight shared roots yields 2,048 masses over both selector values, switches and closed versus full ring weights. All 1,024 one-pair conditional tables in the actual ring obey (7). With \(P_Z\) the normalized full boundary marginal, the fair-boundary proposal followed by ideal completion has \(C=256\sum_z P_Z(z)^2\). Directed rounding on the 41,359,860,001 represented private letters encloses this moment strictly between 2.56199193448 and 2.56199193449. A history-dependent order using biased split writes and one joint exception on each path has full moment above 5.70811 even with ideal completion. The arbitrary-order, original-strength theorem follows from (4)–(6). [Literal transfer and clamped weights](../experiments/literal_guarded_quartet_transfer.py)
