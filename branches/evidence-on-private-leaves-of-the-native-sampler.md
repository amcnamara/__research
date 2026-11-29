# What evidence on private leaves does to the five-row sampler

At the original activity \(t=2^{-256}\), arbitrary signed private-leaf evidence on a core of maximum degree two admits exact microscopic sampling and exact partition evaluation. Degree three already suffices to encode a hard antiferromagnetic Ising sampler. On a connected family with all private leaves pinned false, any polynomial-time proposal of polynomial full reverse second moment would put NP in RP classically, or in BQP for quantum draws. Its unconditioned ordinary source has an explicit satisfying assignment. The evidence is part of this computational task.

The placement of the false pins changes the positive result. For an arbitrary matching of false leaf literals, deterministic relative counting and exact expected-polynomial-time full sampling hold through maximum degree **5 bare** and **7 decorated**. The first excluded degrees, **6 and 8**, admit two settings of the same arbitrarily remote private leaves that change a named root probability by more than **0.1130 and 0.1094**, respectively. There are no core pins in this example. For more widely separated false leaves the positive result extends to the free-leaf degrees **9 and 13**. All statements price the original bare or decorated printer, including every private output. [Free-leaf predecessor](summing-private-leaves-on-mixed-sign-native-expanders.md) · [Complete numbered native partition](the-full-five-row-partition-and-its-quartic-parity-bound.md)

## Summing a partially observed clause

Each of the \(s\) signed source triples contains a distinct occurrence-one raw site. Choose it by name, or take the last occurrence-one site in each row. The input also supplies Boolean pins on any named source sites. Write \(H_j\) for the original path sum at \(j\) true literals, with the shared anchor and closing pads external. For a pair of endpoints having \(j\) true literals, the three possible tables in the literal coordinates are
\[
 G_j=H_j+H_{j+1},\qquad F_j=H_j,\qquad T_j=H_{j+1}\quad(0\le j\le 2).
\]
Here \(G,F,T\) mean free, pinned false and pinned true **after** applying the sign of the designated leaf. If \(B_e\) is the appropriate table, the exact core summand is
\[
 W(x)=2^{s+1}\prod_{e=uv}B_{e,\ell_{eu}(x_u)+\ell_{ev}(x_v)}.
\]
Pinned core coordinates are evaluated at their supplied values. Conditional on the core, each free leaf independently has literal truth one with probability \(H_{j+1}/G_j\). Write its named bit by undoing its sign, keep all prescribed leaves, and draw the shared anchor, ordered paths, helpers, decorations and pads by their exact native conditional. Thus a correct core draw gives full \(C=\sum_\omega P(\omega)^2/Q(\omega)=1\). [Native path factors](sat-loss-at-five-row-private-junctions.md) · [Ordered conditional draw](../experiments/winding_at_signed_five_row_junctions.py)

For \(B=(B_0,B_1,B_2)\), define \(R_B=B_0B_2/B_1^2\) and \(\theta_B=|1-\sqrt{R_B}|/(1+\sqrt{R_B})\). Exact original tables give the following bounds. Both \(\sqrt{R_F}\) lie in \((0,2^{-120})\).

| Printer | \(\theta_G\) | \(\theta_T\) | Rational upper \(\alpha\) for both |
|---|---:|---:|---:|
| Bare | \(0.11574325520\ldots\) | \(0.05186326542\ldots\) | \(115744/10^6\) |
| Decorated | \(0.07944565356\ldots\) | \(0\) | \(79446/10^6\) |

For every positive activity the decorated true literal contributes the same path factor \(4(1+t)\) at both differences. Summing its difference removes the parity dependence of the final path penalty and gives a factor \(1+t\). The remaining ports then multiply separately. This gives \(H_1H_3=H_2^2\) and hence a rank-one \(T\) table. An arbitrary number of such edges can be absorbed into endpoint fields. For either printer one may absorb all rank-one tables, multiply parallel tables and absorb any rank-one products. Keep their constants in \(W\).

A residual graph of distinct-neighbor degree at most two consists of paths and cycles. On each cycle fix its first spin in turn to 0 and 1, propagate two endpoint weights around it including its closing edge, and choose the first spin according to the two resulting weights. The backward messages sample every remaining spin in order. A path uses the same computation with unit closing factor. Multiply component partition values and restore the global constant by evaluating \(W(0)\) relative to the unary and edge factors at zero. The algorithm uses a linear number of rational transfers and polynomial bit work, with arbitrary signs, pins, parallel bonds and activities in \((0,1)\). Residual forests of arbitrary degree also have exact transfer.

## A matching and a separated set

For a positive two-by-two table \(K\), the maximal absolute derivative of the log of the neighbor multiplier \((K_{10}+K_{11}r)/(K_{00}+K_{01}r)\) with respect to \(\log r\) is \(\theta_K\). Signed row and column permutations preserve this value. Combining parallel tables adds their signed log cross ratios, so \(\theta\) of their product is at most the sum of their individual \(\theta\)'s by the addition formula for the hyperbolic tangent.

Delete a root and replace its incident factors one neighbor at a time by their row for the proposed value. This telescopes its exact partition ratio into the multipliers above, each computed on a smaller pinned graph. A length-\(L\) error term follows a site-simple path of \(L\) links. Its Lipschitz coefficient is bounded by the product of the link influences. Expand the parallel-edge bound to count paths of occurrences. Let \(D\) bound the degree in active occurrences. Any fixed root has at most \(D(D-1)^{L-1}\) paths. A computable bound \(A\) on the terminal log-odds magnitude is the largest, over vertices, of the absolute unary log odds plus the sum of the largest absolute endpoint log odds of each incident table. These bounds also hold after any earlier sequential pins and telescoped rows. Ceilings of base-two logs give rational upper bounds in natural-log units. At fixed activity \(A=O(s)\), including when many rank-one edges were absorbed.

Suppose the false-pin occurrences form a matching. Bound each false influence by one and each other influence by \(\alpha\). In incoming weak and false order, the matrix bounding the sum over continuations, on a positive Perron vector, is
\[
 M=\begin{pmatrix}(D-2)\alpha&1\\ (D-1)\alpha&0\end{pmatrix}.
\]
For a weak arrival at a site with no false child, a weak continuation replaces the possible false one. If \(\rho=\rho(M)<1\), the Perron coordinates obey \(h_F=(D-1)\alpha h_W/\rho\ge\alpha h_W\), validating this substitution. A false arrival has only weak children. For \(D\ge2\), \(\rho<1\) precisely when \((2D-3)\alpha<1\); degrees zero and one use direct transfer. The sum of path influences is therefore \(O_D(\rho^L)\). The displayed bounds give \(D=5,7\).

Alternatively assume any two different false occurrences in one component are at least \(\ell\) apart in line-graph distance, where adjacent occurrences have distance one. A site-simple path contains at most \(\lceil L/\ell\rceil\) of them. Its summed influence is at most
\[
 D(D-1)^{L-1}\alpha^{L-\lceil L/\ell\rceil}.
\]
This decays exponentially when \(((D-1)\alpha)^\ell<\alpha\). At \(D=9,13\), the smallest integer distances passing this certificate are **29, 54**, respectively. An explicit growing-width example subdivides every edge of a square grid into an odd path of length at least \(\ell\), and pins the central private literal false on every path. Their density is a fixed positive constant, all signs may vary, and contracting the subdivided paths recovers the grid minor. Parallel occurrences and earlier core pins are allowed. The distance bound uses site-simple paths so that one marked edge cannot be counted twice.

For \(n\) free core variables, multiply either root error bound by \(nA\) to bound the log error of the complete sequential proposal. A bit's log probability is 1-Lipschitz in log odds. The implementation also computes the sum over nonbacktracking paths using the individual combined tables. It takes the smaller certified error; depth \(n\) is exact. In the two stated regimes \(L=O(\log(n(s+1)/\varepsilon))\) suffices. The recursion tree and all rational bit lengths have polynomial size at fixed \(D,t,\ell\). With an \(\varepsilon/2\) log budget, \(W(0)/q(0)\) is within relative error \(\varepsilon\) of the actual pinned partition for \(0<\varepsilon\le1\). With budget \(1/8\), propose \(x\sim q\) and accept with probability
\[
 \frac{W(x)}{2\,W(0)q(x)/q(0)}.
\]
The envelope exceeds every \(W(x)/q(x)\) and acceptance has a constant lower bound. All coins use rationals and the final reconstruction has the exact physical law. Dividing the literal native weight by the relative partition estimate also scores any full compatible word to the corresponding relative accuracy. [Telescoping and rejection](../experiments/counting_cubic_fano_port_words.py) · [Pinned algorithm and transfer](../experiments/evidence_on_private_leaf_bonds.py)

## A matching with two distant evidence settings

Use one false \((+,+)\) bond and \(h\) free \((-,-)\) bonds at each interior vertex of a rooted tree, where \(h=5\) bare and \(h=7\) decorated. Let \(x,y\) be raw odds of 1 sent toward a false and a free parent bond respectively. Define
\[
 w(y)=\frac{G_1+G_0y}{G_2+G_1y},\qquad
 f(x)=\frac{H_1+H_2x}{H_0+H_1x}.
\]
The simultaneous child-to-parent map is \(S(x,y)=(w(y)^h,f(x)w(y)^{h-1})\). The root probability is \(p(x,y)=f(x)w(y)^h/(1+f(x)w(y)^h)\). Both maps decrease coordinatewise. The following decimal endpoints are exact rationals.

| Printer | Low pair \(a\) | High pair \(b\) | Lower bound on \(p(a)-p(b)\) |
|---|---|---|---:|
| Bare | \((.004273533,2.413543685)\) | \((.005359799,3.600584078)\) | \(.1130\) |
| Decorated | \((.000306624,2.562660902)\) | \((.000381272,3.823040825)\) | \(.1094\) |

Direct fraction comparisons give \(S(a)>b,\ S(b)<a\) componentwise. Children at or above their high entries force their parent odds below the corresponding low entries. Children at or below their low entries force their parent odds above the high entries.

Terminate every free-arrival site at common depth \(L\). Each false-arrival site at that depth gets its \(h\) usual free children one level farther, which are then terminated. At each terminal attach three fresh core donors, each on a different edge with its own private leaf. Take terminal signs \(+,-,+\); all donor signs can be positive. The first two leaves are pinned with opposite truths, and the third is free. Every terminal's incoming edge is free, so there is still at most one false edge per site. A donor summed across a bond \(B\) gives multiplier \(U_B=(B_1+B_2)/(B_0+B_1)\) for the positive terminal literal, or its reciprocal for a negative one. Swapping the two observed leaves gives the two outgoing terminal odds
\[
 U_G U_T/U_F,\qquad U_G U_F/U_T.
\]
Their intervals are \((1.6300,1.6301),(4.1318,4.1320)\) bare and \((2.0952,2.0953),(3.9613,3.9614)\) decorated. These straddle both \(y\) entries in their box. Choose the swap according to the parity of each terminal's depth, then reverse all swaps to obtain the other setting. The extra free layer supplies the required \(x\) bound by \(S\)'s first coordinate. Induction proves the root gap for every depth. Both inputs specify the same names, graph, literal signs and observed sites; every changing bit is a private leaf arbitrarily far from the tested root. The matching-degree cutoff is sharp for a uniform decay-of-boundary-influence assertion. The entire tree still admits exact transfer when the evidence is read.

For a connected \(k\)-root test, join independent copies in a path using four free leaves on parallel edges between fresh boundary donors of consecutive copies. Use all four endpoint sign choices. Their product is the constant \(G_0G_1^2G_2\). Use different donors to the left and right, keeping donor degrees at most five. The full physical graph is connected, and the core root law factors after the leaves are summed. Let \(p>q\) be one copy's two exact root probabilities. Consider any joint root report made before learning any of the \(k\) switches, with arbitrary correlations and subsequent informed completion preserving the reports. Write \(m=(p+q)/2,d=(p-q)/2\). Its minimax full reverse moment, allowing the optimal subsequent completion, is exactly
\[
 \left(1+\frac{d^2}{m(1-m)}\right)^k>(1.01)^k.
\]
In one coordinate the midpoint report attains \(c=1+d^2/[m(1-m)]\) against either target. Weight the \(p\) target by \(1/2+d(2m-1)/(4m(1-m))\) and the \(q\) target by the complement. These are probabilities because \(d\le\min(m,1-m)\). The mixture of the **squared** atom probabilities is \(c\) times the squared midpoint probability at both values. Take independent target weights in all cells and apply Cauchy–Schwarz to any joint reporting distribution. This gives \(c^k\) for the average lower bound. Independent midpoint reports attain it, followed by conditional forest transfer after the constant bridges are absorbed, and the original named completion. Reading all evidence before reporting permits \(C=1\).

## Adjacent false pins already encode a hard sampler at degree three

Write \(\lambda=\sqrt{H_0H_2}/H_1\) and \(z=\sqrt{H_2/H_0}\). The all-false leaf table factors exactly as \(F_{a+b}=(H_1/z)z^{a+b}\lambda^{[a=b]}\). Start with a cubic graph having a supplied perfect matching. On every matching edge use two positive core literals and on every other edge use two negative ones. Give each edge a distinct positive private leaf and pin it to zero. Summing incidences at a site with raw bit \(x_v\) gives \(2-x_v\) true endpoint literals. Consequently the native core is exactly the homogeneous Ising law
\[
 P(x)\ \propto\ b^{|x|}\lambda^{e_{=}(x)},\qquad b=1/z=\lambda H_1/H_2 .
\]
Here \(e_{=}\) counts equal adjacent raw bits. All square-root constants in this identification are fixed and computable; the original rational summands and their total scale are explicit. With the leaves free, setting them all true satisfies the ordinary source. With these pins, a perfect ordinary word exists exactly when the core is bipartite. Each matching edge requires a one, each complementary cycle allows at most half ones, so equality everywhere forces both sorts of edges to have opposite endpoints. This logical feasibility test takes linear time.

At either original strength \(0<\lambda<2^{-120}\) and \(1/4<H_1/H_2<1\). The binary cavity map on the cubic tree is \(\phi(r)=b[(1+\lambda r)/(\lambda+r)]^2\). Its unique positive fixed point satisfies \(4\lambda<r<1\) by testing those two endpoints. The magnitude of its log derivative there is
\[
 \frac{2r(1-\lambda^2)}{(\lambda+r)(1+\lambda r)}
 \ \ge\ \frac85(1-\lambda)>1 .
\]
The increasing two-step map has another fixed point on either side (it crosses the diagonal with slope greater than one at \(r\), and maps a compact positive interval into itself). This is the antiferromagnetic tree nonuniqueness regime.

**Why the hardness construction supplies the matching.** Sly and Sun, in *Counting in two-spin models on d-regular graphs*, construct a regular hard join from copies of a bipartite double cover with a fixed number \(K\) of paired edge deletions. Their Proposition 4.2 supplies product approximations on the exposed terminals given each phase. Section 4 then joins the ports of copies along the edges of an arbitrary cubic Max-Cut input. We need a matching in the joined graph for the literal signs. Condition the initial random cubic base on simplicity, an event of probability bounded below, and select a perfect matching of its intact cubic bipartite double cover by Hall's theorem. Given any selected base vertex \(i\), its two sheets together prohibit at most two of the three possible neighbors \(j\) for a deletion of \((i^+,j^-),(j^+,i^-)\). Thus all \(K\) choices avoid the fixed matching with probability at least \(3^{-K}\). This constant is independent of the base size. Distinctness, local tree neighborhoods, the phase estimates and macroscopic expansion hold with probability tending to one on these simple bases. Their intersection with avoidance has positive probability. The union of the retained copy matchings is the required matching of the final cubic join. The fixed-size gadget can be chosen once for each required constant approximation gap. [Sly and Sun, §4, primary preprint](https://arxiv.org/pdf/1203.2602) · [Peer-reviewed publication](https://doi.org/10.1214/13-AOP888)

The gadget can be chosen connected. Here are details to cover this extra restriction. In the cubic configuration model, with probability tending to one every set of \(j\le\delta n\) base vertices spans less than \(5j/4\) edges for sufficiently small fixed \(\delta>0\). For \(l=\lceil5j/4\rceil\), choose the set and \(2l\) internal half-edges, pair them, and divide by the successive matching denominators. The expectation is at most
\[
 \binom nj \binom{3j}{2l}(2l-1)!!/(3n-2l)^l
 \ \le\ [C(j/n)^{1/4}]^j .
\]
The sum is \(o(1)\) by splitting at \(\sqrt n\). The high-probability event persists conditional on simplicity. After \(K\) deletions no component with \(2K<j\le\delta n\) can occur, since its original edge boundary exceeded \(j/2\). A smaller component must touch a deletion; the disjoint, tree-like fixed-radius neighborhoods about the deleted base edges give each endpoint more than \(2K\) surviving reachable vertices. Macroscopic expansion in Sly–Sun Lemma 4.1 excludes two remaining base components, since the two-sheet preimage of the smaller would be a macroscopic disconnected subset of the double cover. The double cover of the resulting connected base is either connected or splits into two equal pieces; expansion excludes the latter. Consequently a connected Max-Cut input gives a connected printed core. Disconnected Max-Cut inputs can be solved one connected component at a time, amplifying the probability of each component's verified cut.

**The second-moment consequence.** In the proof of Sly–Sun Lemma 4.3 the restricted weights of the \(2^m\) phase assignments \(Y\), for a cubic input \(H\) of \(m\) vertices, lie between
\[
 A\, (1-\zeta)^{2m}\,u^{2k\,\mathrm{cut}(Y)}
 \quad\text{and}\quad
 A\, (1+\zeta)^{2m}\,u^{2k\,\mathrm{cut}(Y)} ,
\]
with \(u=\Theta/\Gamma>1\), \(A\) independent of \(Y\), and a fixed number \(k\) of port groups. Their phase is computable from the spins in each constant-size copy, with their tie convention. For every fixed \(\delta_0>0\) choose \(k\) sufficiently large at a fixed small \(\zeta\). Summing the upper bounds on cuts worse than \(\mathrm{MaxCut}(H)-\delta_0m\) and retaining just one optimum in the denominator bounds their total target probability by
\[
 \left[2\left((1+\zeta)/(1-\zeta)\right)^2u^{-2k\delta_0}\right]^m
 \le 2^{-m}.
\]
Use a sufficiently small \(\delta_0\) for the cubic Max-Cut approximation gap. If a full printed proposal \(Q\) has reverse moment bounded by a polynomial, the event of reading out an actual cut at this accuracy has \(Q\)-probability at least \((1-2^{-m})^2/C\). Repeated draws and scoring the cut give a one-sided randomized decision on the hard gap in polynomial time. Expected-polynomial draws can be truncated with polynomial slack to preserve inverse-polynomial success. The same reduction uses quantum draws as bounded-error subroutines and requires no oracle for proposal density. The target is the physical law **conditioned on the specified source leaves**. A quantum algorithm achieving this uniform moment would imply \(\mathrm{NP}\subseteq\mathrm{BQP}\) and hence \(P=NP\) under \(P=BQP\). Existence of such an algorithm remains a separate premise. A classical partition FPRAS on the same degree-three class would imply \(\mathrm{NP}=\mathrm{RP}\) by the partition part of Lemma 4.3 and the same surviving-matching argument. [Sly–Sun phase comparison](https://arxiv.org/pdf/1203.2602) · [Alimonti and Kann, cubic Max-Cut hardness](https://doi.org/10.1016/S0304-3975(98)00158-3)

**Converse for the proposal task.** With an NP decision oracle, associate to every complete pinned word of native loss \(j\) exactly \(2^{256(M-j)}\) accepting padding strings, where \(M\) is the number of native rows. Require the first \(256j\) of \(256M\) padding bits to vanish. Membership is polynomial, and both child weights of any free-bit prefix are now ordinary integer counts up to the same factor. Stockmeyer's randomized approximate counting with an NP oracle provides both counts to relative error \(\xi\) with joint success probability \(1-\xi\), with polynomial cost in the input and \(1/\xi\). Approximate a count by a constant factor and apply the same algorithm to a Cartesian power of \(O(1/\xi)\) copies and take the corresponding root if an arbitrarily fine multiplicative factor is desired. These operations use polynomial-bit bounds. [Stockmeyer, *On Approximation Algorithms for #P*](https://epubs.siam.org/doi/10.1137/0214060)

Use fresh randomness at each of \(N\) free writes and set \(\xi=1/(40\max(1,N))\), reserving a constant fraction of the precision for numerical rounding. On a good call the normalized probability of either actual child is at least \((1-\xi)/(1+\xi)\) times its target conditional. A bounded-time rational coin can keep at least \(1-\xi\) of this mass on each outcome: for a denominator \(D\), take \(B\) fair bits with \(2^B\ge D/\xi\), use the largest initial multiple of \(D\) for an exact uniform residue, and assign the leftover arbitrarily. Invalid estimates can use any fallback on the two free bits. Thus each integrated transition is at least \(1-4\xi\) times the correct one on **every** prefix. Multiplication gives \(Q(\omega)\ge0.9P(\omega)\) for every full word. If \(\mathrm{SAT}\in\mathrm{BQP}\), amplify the polynomially many adaptive NP decisions within the per-call failure allowance. The same construction is classical when \(\mathrm{NP}=\mathrm{RP}\). Together with the certified-cut readout, a uniform quantum polynomial-moment proposal for this degree-three pinned family is **equivalent to** \(\mathrm{SAT}\in\mathrm{BQP}\); its classical counterpart is equivalent to \(\mathrm{NP}=\mathrm{RP}\). Neither algorithmic premise is known.

For a zero-field control take any connected four-regular graph and alternate two colors along an Euler tour. Its even number of edges gives two of each color at every vertex. Assign \(++\) on one color and \(--\) on the other, again pinning every private leaf false. Every word has exactly \(|E|\) true literal endpoints; hence the number of edges seeing zero truths equals the number seeing two. Its exact summand is \(2^{s+1}H_1^s\lambda^{e_=}\). The colds above also lie strictly inside the zero-field four-regular nonuniqueness regime.

## Reproduction

    python3 -B experiments/check_evidence_on_private_leaf_bonds.py
    python3 -B experiments/check_native_sampling_after_summing_private_leaves.py

The first program enumerates actual signed native one-clause words, sums arbitrary leaf and core pins, scores sequential conditionals and full named draws, and checks the strictly truncated cycle odds. It tests a degree-saturating false matching, subdivided cliques, the two antitone boxes, independent forest messages on the actual joined boundary print, and the minimax identity. Further controls compare both Ising identities at individual native core words, count allowed paired deletions over actual double-cover matchings, check the degree and retained matching after joining the terminals, and verify the padded child counts and bounded-time coin inequality on actual native prefixes. [Exact checker](../experiments/check_evidence_on_private_leaf_bonds.py)
