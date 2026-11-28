# Exact sampling for two overlapping positive path rounds

On the unsigned connected XOR path with 24 outputs per edge, take two rounds of arbitrary tables. Each table reads at most three edge parities. Within a round the scopes are disjoint. Give each failed table rational weight \(\eta\) and each preferred entry weight one. **For \(2^{-44}\le\eta\le1\), the full microscopic law has an exact classical sampler in expected polynomial bit time** at every original fixed compiler strength and every legal private-edge order. This includes the proposed endpoint \(2^{-43}\), arbitrary parent pins, and pins on any subset of the edge parities. The sampler takes the printed rows and the two rounds as input and returns every named Boolean variable and cyclic color. Its full reverse second moment is one. The much smaller fixed penalty used for the guarded first-edge SAT reduction remains outside this interval. [Printed sampler](../experiments/joint_positive_path_heat_bath.py) · [Cold two-round reduction](two-positive-rounds-on-the-first-physical-path-parity.md)

## The likelihood relative to the all-even word

Let \(W(z)\) be the sum of the original microscopic weights with complete parity word \(z\in\{0,1\}^k\), and let \(L(z)=\eta^{B(z)}\) for the number \(B\) of failed tables. The joint marginal is proportional to \(W(z)L(z)\). In \(L(z)/L(0)\) each table disjoint from the odd set contributes one. Every other table contributes between \(\eta\) and \(\eta^{-1}\). At most \(2|z|\) tables meet that set. The unnormalized all-even mass is \(W(0)\eta^{B(0)}\), including when \(B(0)\) is linear in \(k\).

In homogeneous selector phase \(b\), write \(s_b=[1-(1-2p_b)^{24}]/2\) and \(q_b=s_b/(1-s_b)\). Here \(p_0=\lambda/(1+\lambda)\), \(p_1=2\lambda/(1+\lambda)^2\), and the physical penalty satisfies \(0<\lambda\le2^{-96}\). Set \(q_-=q_0\) and \(q_+=q_1\). In either canonical phase changing one parity changes the log of the physical correction to its homogeneous mass by less than \(1/500\). Summing the two phases preserves the bounds on the odd-to-even odds. Thus for every complete exterior the joint odds lie in
\[
 [e^{-1/500}q_-\eta^2,\ e^{1/500}q_+\eta^{-2}],\qquad
 q_+\le 48\lambda/(1-48\lambda)<49\lambda .
 \tag{1}
\]
The last bound uses \(s_b\le24p_b\). The uniform upper odds are below \(1/5\) at \(2^{-44}\). At \(2^{-43}\) the conditional probability of one is below \(1/20\). Conditioning on additional individual parity pins preserves these statements. [Local physical comparison](a-finite-copy-penalty-erases-the-first-path-readout.md#local-physical-comparison-at-every-original-strength)

## Summing the influence of marked work

The homogeneous mass at a complete word is \(A_b(z)=E_b(1-s_b)^kq_b^{|z|}\). There are \(N\ge121k\) selectors with one reward each. In the free reference every reward gives active-to-passive ratio \(2/(1+\lambda)\). The free parents give the same ratio per bit, fixed parents give at least one, and each integrated work copy gives \((1+\lambda)/(1+\lambda^2)\ge1\). Equality and probe sums agree. Consequently
\[
  A_0(z)/A_1(z)\le[(1+\lambda)/2]^N(1-s_1)^{-k}.
\]
In units of its homogeneous term the entire passive chart has weight at most \(F<2^{k/200}\), also with parent pins by the uniform minority and spacer bounds. Let \(Z(z)\ge1\) be the active marked partition with the original cap on each connected component, before enforcing the total majority. The active configurations removed by that last check have weight at most \(2^{-N}\) in homogeneous units. Both \(F^{1/k}\) and \((1-s_1)^{-1}\) are below \(1.01\). Since \((1+\lambda)(1.01)^2/2<3/5\), the genuine full mass satisfies
\[
       \left|\log W(z)-\log A_1(z)-\log Z(z)\right|\le2(3/5)^N .            \tag{2}
\]
Any common physical unit is included in \(E_b\). Multiplication by the two table rounds leaves this comparison valid at each word. [Homogeneous factors and chart tail](drawing-fractional-powers-of-physical-matching-orientations.md#the-dominant-phase-at-every-orientation) · [Pinned physical path construction](observing-the-parity-of-the-physical-xor-outputs.md)

In the fixed-parity host assign rates \(r_v=\lambda\) to selectors and \(r_v=\theta\) to spacers. The sum in any closed neighborhood is at most \(\zeta<1/64\). Edge \(i\) has a zone of rate \(d_i\le120\lambda+1008a\theta<1/640\), since \(a\theta<1/(700\cdot1024J)\) and \(J\ge1\). A connected marked set \(C\) has activity bounded by \(\prod_{v\in C}r_v\). It reads the parity of an edge only if its support touches that edge's zone. The parent joins can connect distant marks, but an untouched parity block retains its homogeneous factor for either value of either parent. Each marked vertex meets at most two edge zones. [Physical host and activities](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table)

Apply the rooted-tree bound for this host to the single zone of \(i\). In the connected-cluster series of \(\log Z\), the sum of absolute majorants for lists touching that zone, each multiplied by its total site count \(s\), is at most \(B_i=2d_i/(1-8\zeta)<1/280\). In detail, the spanning-tree bound on the incompatibility coefficient and the rooted plane-tree count at a marked vertex give \(\sum_{C\ni v}2^{|C|}\prod_{w\in C}r_w\le2r_v/(1-8\zeta)\). The incompatible child sums exponentiate to at most \(\exp[2\zeta|C|/(1-8\zeta)]\le(4/3)^{|C|}\), leaving the factor \((3/2)^s\ge s\) in the rooted bound. A mixed difference \(\Delta_i\Delta_j\) reads both edges on one cluster list. Its four corner values and at most \(2s\) edge reads give
\[
       \sum_{j\ne i}\|\Delta_i\Delta_j\log Z\|_\infty\le8B_i .
 \tag{3}
\]
Here \(\Delta_i\) subtracts the value with bit zero from the value with bit one. The absolute majorants hold before taking the supremum over the exterior. [Rooted physical expansion](drawing-fractional-powers-of-physical-matching-orientations.md#influence-across-two-orientation-bits) · [Fernández and Procacci's tree bounds](https://arxiv.org/abs/math-ph/0605041)

Let \(c_{ij}\) be the maximum change in the conditional one-probability at \(i\) on flipping \(j\). At most four neighbors share a table with \(i\). For each of them (1) gives \(c_{ij}<1/6\), even if that neighbor changes the local preference in both rounds. At any other \(j\), only \(W\) contributes a mixed log difference. The logistic map is \(1/4\)-Lipschitz, and \(\log A_1\) is affine in the bits. By (2) and (3), the sum of the physical contributions away from the table neighbors is bounded by
\[
                 2B_i+2k(3/5)^N<1/100 .
\]
The bound on mixed log differences is symmetric in \(i,j\), and the table-neighbor relation is undirected with degree at most four. Both row and column sums of \(c\) are therefore less than \(4/6+1/100<3/4\). At the requested endpoint they are below \(4/20+1/100\). All estimates survive any fixed exterior pins.

## An exact conditional update and an exact endpoint

Resample one uniformly chosen free parity given all the others. Once these others are fixed, the at most two incident tables give two known weights for the free bit. Pin every other edge parity as an individual block and multiply the two entries of the remaining physical parity block by these weights. The existing disjoint-block sampler then draws the exact conditional. Its marked work sums, local draws, and homogeneous reference all use the same two weighted entries. The pointwise minority bound and the host incidence estimates still apply because every local weight is nonnegative and the scope stays within one edge block. When at most three free bits remain, collect all their incident tables in one weighted block and draw them together. [Weighted disjoint blocks](../experiments/soft_disjoint_path_parity_tables.py) · [Physical block sampler](sampling-disjoint-tables-of-physical-path-parities.md)

For \(f>0\) free bits, couple the random-site chain using common sites and thresholds. The next expected Hamming distance is at most \(1-1/(4f)\) times the current expectation. This follows first for one disagreement by the column sum and then along a Hamming path. Total variation from stationarity after \(T\) updates is at most \(f\exp[-T/(4f)]\). By (1), either choice of each successive free bit has probability at least \(q_-\eta^2/4\), also after averaging the unexposed bits. With \(d=\lceil\log_2(4/(q_-\eta^2))\rceil\), the least atom on this fiber is at least \(2^{-df}\). The horizon
\[
             T=4f\bigl(df+B+\lceil\log_2 f\rceil+2\bigr)
\]
from a uniform start gives \(|A(z)/P(z)-1|\le2^{-B-2}\) for endpoint law \(A\) and target law \(P\). A fixed \(B\) already gives a bounded full reverse second moment after exact completion.

For exactness count the \(H\) named Boolean sites and take \(B=H+2f+10\), \(\rho=2^{-B}\). With probability \(1-\rho\) return the chain endpoint. On the other branch sample the positive residual \([P-(1-\rho)A]/\rho\). Enumerate the \(2^f\) compatible words there. Each rational target weight is \(W(z)\eta^{B(z)}\), computed by enumerating at most \(2^H\) Boolean assignments and contracting the cyclic three-color matrices. The finite chain starts uniformly and uses the exact heat-bath ratios of these same weights.

For a cumulative residual error at most \(2^{-t-2}\), round pair conditionals and the vector after each whole time step down on a grid of mesh \(2^{-D}\). Stochastic contraction bounds the endpoint vector's \(\ell_1\) error by \(T(2^f+2)2^{-D}\). Taking \(D\ge f\) and \(2^D\ge2^{B+t+2}[1+T(2^f+6)]\) suffices. Refine a single uniform binary real against the resulting cumulative enclosures until its atom is determined. At a precision \(t\) the probability of ambiguity is \(O(2^{f-t})\), so starting at \(t=f+4\) requires only a constant expected number of additional precision levels. The residual computation costs \(2^{H+f}\) times a polynomial in the printed input in expectation on that branch, which its coin pays. Finally draw all parents, individual outputs, gates, selectors, rewards and colors from the exact path sampler given the selected complete word. The two rounds are constant on that conditional space. [Exact correction of Göbel, Liu, Manurangsi and Pappik](https://arxiv.org/abs/2410.00882) · [Physical endpoint computation](drawing-fractional-powers-of-physical-matching-orientations.md#exact-local-choices-and-a-rare-correction)

There is also a randomized relative count. Use the deterministic clamped count for \(W(0)\) and retain the exact \(L(0)\). Estimate \(P(0)\) by multiplying the successive conditional probabilities of a zero using fresh pinned draws. Each probability is at least \(5/6\), so \(O(k^2\epsilon^{-2}\log(k/\delta))\) draws per position give the product to relative error \(O(\epsilon)\) with failure probability at most \(\delta\). Dividing \(W(0)L(0)\) by this product estimates the two-round partition in common physical units.

## A growing control with a failed table at every pair

Take even \(k\ge4\). The two rounds are the two alternating matchings of the cyclically ordered path parities, each pair preferring Boolean OR. Then \(L(0)=\eta^k\). Independent global rejection from the unweighted physical sampler accepts with probability at most \(\eta^k(1+e^{1/500}q_+\eta^{-2})^k<2^{-42k}\) at \(\eta=2^{-43}\). This follows by bounding \(W(z)/W(0)\) one flip at a time and retaining \(W(0)\) in the unweighted denominator. Conversely, on any subset of the \(k/2\) alternate sites every added one repairs two distinct tables. Summing these words gives \(P(0)\le(1+e^{-1/500}q_-\eta^{-2})^{-k/2}\). Both estimates concern the actual physical law at every original strength and order.

The checker evaluates 12 transfer partitions of the homogeneous OR cycle through 64 sites, verifies 2,496 detailed-balance pairs, and runs the sampler's ordinary finite-horizon branch on six growing reference instances. On a reduced four-edge physical ring, independent literal transfer sums evaluate all sixteen parity masses and certify fourteen weighted clamp sums, 48 local ratios and three complete named draws with pins. A separate control decodes 6,599 relabeled private rows of the 24-copy path. An unpinned 24-copy draw on a reduced one-edge ring checks all 124 named bits and 1,530 cyclic colors against the literal weight. The rational residual check compares 48 cumulative boundaries and forces its exceptional branch. [Reproducible controls](../experiments/check_joint_positive_path_heat_bath.py)
