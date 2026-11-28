# Sampling and scoring physical cycle histograms at a short fixed spacer

On the connected zero-sign equality cycle, group the printed private edges into the consecutive packets specified below. There are original fixed compiler strengths at which the following hold simultaneously.

* For any subset of pinned raw source bits, the clamped **full physical** partition has a deterministic relative approximation scheme, uniform in the pins. The computation includes both selector phases, all gates and rewards, and the exceptional probe bridge.
* From the printed weights one can draw a logarithmic-length pattern histogram, return its **exact normalized proposal probability**, and reconstruct a uniform labeled word with that histogram. Sampling and scoring a draw together take expected polynomial bit time. With ideal conditional completion the full relative second moment is at most \((1+\eta)(n+1)\), where the chosen rational accuracy \(0<\eta\le1/2\) can be inverse polynomial. This controls every fiber's contribution.
* The source sampler and its score at a prescribed raw word take polynomial time. For a prescribed histogram the deterministic exact score uses \(\operatorname{poly}(n,1/\eta)\,|F|\) time for its fiber \(F\). Some legal histograms have \(|F|\ge\exp(\Omega(n/\log n))\). The scoring guarantee is an average over the generator's own draws. A worst-case polynomial score at every prescribed histogram remains open.

We take the **least** allowed original spacer length after choosing the fixed body and selector strengths. On these very layouts the separate-bridge strip construction fails its stated \(d^2\kappa<1/2\) condition. Grouping whole selector equality packets bounds the number of random dependencies per selector independently of its multiplicity. [Original compiler](interior-selector-marginal.md) · [Separate-bridge strip construction](regeneration-blocks-for-physical-cycle-sampling.md) · [Ideal histogram benchmark](growing-pattern-histograms-on-the-physical-cycle.md)

## The labeled layout and its fixed boundary comparisons

Use the square Margulis selector graph, dropping loops from the body and keeping multiplicities. In cyclic raw order give the first \(n\) selector indices to the pins and the next \(2n\) to the forward and reverse equality implications in pairs. Use the two implications with repeated last literal and first literal at the current raw site. Order the private edges as follows.

1. For each raw site \(i\), place its pin and both five-clause gate packets of the edge \(i,i+1\). Put the \(a\) repetitions of each clause together. Each such site uses \(11a\) private edges.
2. Place the \(N\) reward packets in selector order. For each nonloop selector edge in lexicographic endpoint and multiplicity order, place its \(2aJ\) directed equality occurrences together.
3. Append the read-only probe, with the one shifted connector on its outgoing bridge. In all positions use the original length-\(K\) spacers.

Break each between-packet bridge at its first interior ternary site. Denote its color by \(u\). For \(K\ge2\), one adjacent packet receives a bridge of length one and the next receives one of length \(K-1\). Interior bridges within packets keep their full length. For prescribed bordering \(u,v\), raw inputs and selectors, denote the positive packet weight by \(W_i\). Sum its private gates or reward, its private edge endpoints and its interior ternary sites. Each packet has constant size at fixed strengths. Positive three-state transfer computes its entries, also allowing the shifted edge. Given all separator colors, the product of packet weights reconstructs the joint weight. Summing those colors reconstructs the literal physical trace.

For \(b\in\{0,1\}\) compare the homogeneous word \(b^N\) with the word obtained by flipping the selectors in \(S\). First fix all private gate and reward bits as well as the raw bits and all boundary colors. Let \(d_c\) be the number of changing private edge controls and \(t_c\) the number of touched packets. Deleting bridges incident to changing pairs gives at most \(\rho^{2d_c}\) distortion in the isolated penalty ratio from full internal bridges. The boundary bridge halves give at most \(\rho_1^{2t_c}\), where \(\rho_1=(W+2)/(W-1)\), \(W=1024\). To see this, use the independent isolated edge-pair laws before putting back the ordinary bridge factors and the two fixed-color boundary factors of each packet. After removing factors incident to changing pairs the remaining expectation is identical at the two assignments. Each deleted factor varies within its stated ratio, including for the shifted connector. The isolated probe has constant total at either control. [Local bridge deletion](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

Each selector affects at most one raw work packet, one reward, its at most \(\Delta=8\) selector-edge packets, and the probe. The compiler has \(d_c\le D_1|S|\), \(\rho^{2D_1}\le2\), and \(t_c\le(\Delta+3)|S|\). For \(|S|\le N/2\) the isolated comparison penalizes at least \((Jh-5)|S|\) net violations, where \(h>0\) is the fixed edge expansion bound. The same estimate holds after summing the private Boolean bits, since it holds for each assignment with those bits fixed. Consequently **at every raw and ternary boundary word** the product of changed packet weights relative to homogeneous weights obeys
\[
     \prod_i\frac{W_i(b^N\oplus{\bf1}_S)}{W_i(b^N)}
       \le q^{|S|},\qquad
     q=3\lambda^{Jh-5},\qquad
     2\rho_1^{2(\Delta+3)}<3.                                  \tag{1}
\]
The arguments of \(W_i\) suppress the common raw and color values. This is a joint bound on all touched packets and selector equality costs.

## A homogeneous path with arbitrary pins

Fix an initial raw bit and a seam color. Close the source at the end of its \(n\) work packets and close the ternary trace after the probe. Incompatible choices with the prescribed pins are omitted. The remaining path states record the raw bit and separator color on the work portion and just the color on the other packets. They have at most six values. At a pinned position restrict its allowed state set. In a homogeneous selector chart, the ratio of largest to smallest entries of any packet on its allowed adjacent state sets is at most
\[
                 C_*=\rho_1^2(342/341)^{11a}.
\]
Changing the two separator colors costs at most the two boundary bridge ratios. At a raw packet, changing its two raw bits changes at most \(11a\) microscopic factors of values 341 and 342, uniformly with the same interior variables. Sum over those variables. The other packets have only the boundary-color comparison, irrespective of \(J\). End restrictions and pins preserve the bound.

Positive backward messages \(h_i\) give the homogeneous path partition \(H_{b,\mathrm{seam}}\) and transition rows proportional to \(W_i(y,z)h_i(z)\). Every row dominates \(\epsilon_0 h_i(z)/\sum h_i\) with the same rational \(\epsilon_0=1/(2C_*)\), independent of \(J,K\) and of the pins. Thus each step can refresh independently of its input with probability \(\epsilon_0\), otherwise using a residual transition. A random function sampled with the specified residual law in each row implements the latter. All alphabets are of fixed size.

Partition the transitions in order into blocks of lengths from \(B\) to \(2B\). Shorter total paths have bounded size at fixed strengths. On a block of length \(L_j\), let \(a_j=(1-\epsilon_0)^{L_j}\) and \(z_j=a_j/(1-a_j)\). Give each block independent flags conditioned on at least one refresh, along with refresh values and residual functions. Marking a block overrides all its flags to residual. Summing marks \(D\) with relative weight \(\prod_{j\in D}z_j\) and common factor \(\prod_j(1-a_j)\) recovers the original path.

The host has one object per selector or block. A selector lists the packages needed to read both endpoint states of all its packets. For a state produced in block \(j\), list packages \(j,j-1\), omitting the fixed initial state. Each selector lists at most \(3(\Delta+3)\) packages, since adjacent states use at most three collectively. A block lists itself and its predecessor. Join objects sharing a package, selectors sharing a packet and selector-expander neighbors. Any one package serves states in at most two adjacent blocks and the neighboring endpoint of their packets. Each such packet involves at most three selectors. A degree bound is \(d=1000(\Delta+3)^2 B\), independent of \(aJ\) at fixed \(B\). The total host size is at most \(8N\), since there are \(n+N+\Delta N/2+1\) or fewer packets.

For occupied sets consisting of selector flips and block marks, a read through a marked predecessor stays in the same occupied component. Following such predecessors reaches a good block, whose last refresh determines its terminal state from its own package, or reaches the fixed initial state. Distinct occupied components therefore use disjoint packages. Changes within a given packet all belong to the same component. On each connected occupied component \(C\) with selector part \(S_C\), take the expectation of its own product of changed-packet ratios and mark factors. Impose \(|S_C|\le N/2\). By (1) its activity satisfies \(0\le w_C\le q^{|S_C|}\prod_{j\in D_C}z_j\). The expectation uses only \(O(|C|)\) packages, and enumeration costs \(\exp(O(B|C|))\operatorname{poly}(n)\) bit operations at fixed strengths. The weight factors for distinct separated components. [Marked-predecessor argument](regeneration-blocks-for-physical-cycle-sampling.md#local-components-with-random-dependence-lengths)

## Choosing fixed constants and counting clamped mass

Fix rational lower bounds for the compiler expansion and gap, and take \(a\) to be the least integer meeting the original two penalty conditions. Take \(B\) to be the least positive integer for which \((1-\epsilon_0)^B/[1-(1-\epsilon_0)^B]\le1/(1000d^2)\) with the displayed linear \(d(B)\). This choice exists by exponential decay. Increase \(J\) until \(Jh-5\ge1\), \(q\le1/(1000d^2)\), and the short-spacer test in the next paragraph holds. With \(D_0=a(7+J\Delta)+1\) and \(D_1=a(5+2J\Delta)+1\), let \(K=K(J)\) be the least integer at least two satisfying the three original spacer inequalities. These rules specify constants without a physical partition computation.

For the last test require \((2aJ)^2\kappa\ge1\) at \(K(J)\), where \(\kappa=3/(W^K-1)\). For large \(J\) the original inequalities allow any \(\kappa\le c/(aJ)\) for sufficiently small absolute \(c>0\), and require \(\kappa\le C/(aJ)\) for a fixed \(C\). The least integer \(K\) consequently gives \(\kappa=\Theta(1/(aJ))\), including the fixed factor from rounding a power of \(W\). Thus the test eventually holds. In the earlier host with a separate object for each physical bridge, any selector incident to a nonloop edge touches at least \(2aJ\) distinct outgoing bridges of its private occurrences. Its degree bound necessarily has \(d_{\rm old}^2\kappa\ge1\) here. This explicitly places the instance outside that construction's stated small-activity regime. [Original strip condition](regeneration-blocks-for-physical-cycle-sampling.md#local-components-with-random-dependence-lengths)

In the packet host put \(R=1/(1000d^2)\). The activities obey \(w_C\le R^{|C|}\). The positive gas with these per-component selector caps has a deterministic relative approximation scheme by the connected-support proof for \(d^2 R<1/100\). Its vertex-deletion recursion gives zero-freeness in \(|u|\le2\) upon replacing \(w_C\) by \(u^{|C|}w_C\). Computing \(O(\log(N/\delta))\) coefficients of the log partition gives relative precision \(1+\delta\) in \(\operatorname{poly}(n,1/\delta)\) bit time. That proof also applies with no separate size cutoff on components, since a coefficient of order \(j\) uses components of size at most \(j\). [Counting proof and bit operations](generating-adverse-orders-on-the-physical-cycle.md#counting-and-sampling-the-isolated-chart-at-every-original-strength)

All globally canonical selector words appear in their majority chart, using a fixed tie convention. Some wrong-majority words can also enter the component-capped gas. Their mass relative to its empty term is at most
\[
          2^N q^{N/2}(1+R)^{8N}\le 2^{-N}.
\]
This follows by multiplying the pointwise component estimates and summing all candidate flip and mark sets. The empty term has weight one. Multiply each chart count by \(H_{b,\mathrm{seam}}\prod_j(1-a_j)\) and sum the two chart values and compatible seam labels. The resulting sum bounds the physical clamped partition from above and the relative discrepancy is \(O(2^{-N})\), with the same bound for every raw pin prescription. To reach precision \(\delta\) below that error, enumerate directly when \(N=O(\log(1/\delta)+1)\). All site and edge multiplicities are fixed. These operations give the claimed deterministic clamped counts.

## A normalized histogram law with an exact score

Let \(\pi\) be the actual physical source marginal. For each prefix of the indexed raw word, count the two clamped children to common relative accuracy \(\delta=\eta/(100n)\). Normalize these two positive rational estimates. Round the conditional probability of one to a grid of denominator \(2^b\), with \(2^{-b}\le\eta\epsilon/(100n)\), and take the complementary number of ticks for zero. The original compiler gives the uniform single-site floor \(\epsilon=[1+(342/341)^{21a}]^{-1}\), including after arbitrary source pins. Each of the two tabulated probabilities consequently has multiplicative error at most \((1+\delta)^2\) before rounding and changes by at most \(\eta\epsilon/(100n)\) when rounded. Fix deterministic tie breaking and deterministic count approximants. Multiplying down the path defines an exactly samplable and exactly scorable law \(q\) with
\[
       (1+\eta)^{-1}\pi(x)\le q(x)\le(1+\eta)\pi(x)
              \quad\text{for every indexed }x .
\]
Indeed each ratio in either direction is at most \(1+\eta/(10n)\), and their product is at most \(1+\eta\) in the stated range. All raw probabilities have the same denominator \(2^{bn}\). Fresh \(b\) fair bits implement every transition exactly.

Draw \(x\sim q\) and its histogram \(H=H_\ell(x)\). The generated histogram probability is the rational number
\[
                    q_H(H)=\sum_{y\in F_H}q(y) .
\]
After the uniform Euler reconstruction the proposal at \(y\) is \(q_H(H)/|F_H|\). For every feasible \(H\), the ratio of \(q_H(H)\) to the true mass is between \(1/(1+\eta)\) and \(1+\eta\). In particular
\[
     C\le(1+\eta)\sum_H |F_H|\sum_{y\in F_H}\frac{\pi(y)^2}{\pi(F_H)}
       \le(1+\eta)\,\mathbb E_\pi |F_{H_\ell(X)}|
       \le(1+\eta)(n+1).
\]
The final inequality takes \(\ell=2\lceil14\ln n/[-\ln(1-\epsilon)]\rceil\) for sufficiently large \(n\). For the finitely many smaller sizes, use full-length patterns and enumerate directly. The packing estimate bounds the contribution of large fibers even when their probabilities are very small. Ideal physical completion preserves exactly this source moment. [Finite-energy packing bound](growing-pattern-histograms-on-the-physical-cycle.md#bounding-the-expected-size-of-the-fiber-including-rare-words)

To return the exact score, enumerate the distinct indexed Euler words of the observed pattern multigraph. Start at each used vertex and extend by each distinct available next bit. Decrement its edge multiplicity and continue only if the residual multigraph has an Euler trail from the new vertex to the initial one. Test its degree imbalance and weak connectivity on all used vertices and endpoints, allowing an empty residual when the endpoints agree. Every visited feasible prefix has an extension. The search has \(O(n|F_H|)\) feasible prefixes and polynomial delay, counts each indexed word once, and sums their integer numerators over the common denominator. The exact score therefore has polynomial bit length even for a large fiber. The last-exit tree determinant gives \(|F_H|\) and an exact uniform reconstruction in expected polynomial bit time on every feasible input. [Euler count and sampler](growing-pattern-histograms-on-the-physical-cycle.md#sampling-an-indexed-word-with-the-supplied-pattern-counts)

Under the proposed histogram distribution the expected number of terms in the exact score is at most \((1+\eta)(n+1)\). The expected joint bit cost is polynomial. More precisely, the probability that scoring needs more than \(n\) words is at most \((1+\eta)n^2(1-\epsilon)^{\ell/4}\). A fiber larger than \(n\) requires at least one repeated cyclic half-length pattern, to which the disjoint-witness bound applies. Increasing the fixed multiple of \(\log n\) makes this probability at most \(n^{-D}\) for any prescribed fixed \(D\).

For a worst-case input to this evaluator, take \(m=\lfloor n/(\ell+2)\rfloor\) equal-width blocks chosen between \(1\,0^{\ell+1}\) and \(11\,0^\ell\), with a fixed number \(\lfloor m/2\rfloor\) of the second kind. Pad the common residual length with zeros. Runs of ones are separated by at least \(\ell\) zeros, so every arrangement has identical length-\(\ell\) counts, and their indexed words are distinct. Thus the enumeration can require \(\binom{m}{\lfloor m/2\rfloor}\) terms. This lower bound concerns the displayed evaluator. It leaves open a different worst-case polynomial scoring algorithm.

The exact checker compares 36 literal twisted ring traces with split packet products and 1,296 fixed-boundary weight ratios. On the actual nine-selector three-site cycle it checks 2,560 pinned transfers covering 4,096 raw and selector words. The dyadic and Euler controls compute 184 complete histogram scores on 2,072 indexed words and test 280 repeated-block arrangements. These finite tests use small multiplicities for direct enumeration. [Exact transfer and scoring controls](../experiments/physical_cycle_histogram_scores.py)

    python3 -B experiments/physical_cycle_histogram_scores.py
