# Sampling disjoint tables of physical path parities

Pair the edge parities of the 24-copy XOR path arbitrarily and prescribe the XOR in each pair. At **every original fixed strength and every private-edge order** the full physical conditional has an exact expected-polynomial-bit-time sampler and deterministic relative counts. All parents and individual output bits can start free. The pairs may have arbitrarily large separation in the path and in the printed ring. On \(k=2m\) matched edges the evidence has both rank and nullity \(m\). The result also allows parent pins, unobserved edges and any nonempty allowed parity table on disjoint sets of at most **three** edges. It gives the observation likelihood and the probability of each specified complete physical atom. [Single-edge theorem](observing-the-parity-of-the-physical-xor-outputs.md) · [Implementation and printed entry points](../experiments/disjoint_xor_parity_blocks.py)

If all pairs are required to differ, every polynomial mixture of proposals independent across the two sides of the matching has exponential full relative second moment, even allowing unrestricted dependence within either side and arbitrary microscopic completion. The exact conditional sampler supplies the required shared information across a linear number of pairs.

## The marked conditional table

In chart \(b\), put \(p_0=\lambda/(1+\lambda)\), \(p_1=2\lambda/(1+\lambda)^2\), and let \(\sigma_e\) be the XOR of public output signs on edge \(e\). In the closed reference, summing the gates makes the 24 outputs independent at fixed parents. Changing a parent difference complements all 24 preferred outputs on its edge, preserving their parity. Its reference parity factor is therefore
\[
        G_{be}(z)=\tfrac12[1+(-1)^{z\oplus b\sigma_e}(1-2p_b)^{24}].
\]
For a prescribed XOR \(t\) on \((e,f)\), the joint reference probability is \([1+(-1)^{t\oplus b(\sigma_e\oplus\sigma_f)}(1-2p_b)^{48}]/2\). More generally for an allowed table \(A_I\subseteq\{0,1\}^{I}\) on a block \(I\), sum \(\prod_{e\in I}G_{be}(z_e)\) over \(z\in A_I\). Every such factor is strictly positive and independent of the parents, including when some parents coincide between edges. The reference mass is the original homogeneous prefactor times the product of these block factors, and the unpinned reference parents still have their independent chart laws.

For the physical calculation, retain the actual selector word and the left colors at opened spacers. At each copy sum its five work bits conditionally on output \(y\), using the actual controls, opened-spacer factors, printed shifts and current parents. Call the two resulting numbers \(L_j(0),L_j(1)\). On each edge calculate the even and odd entries \(V_e(0),V_e(1)\) by the two-state parity recursion. The full marked block table is exactly
\[
                      \sum_{z\in A_I}\prod_{e\in I}V_e(z_e).
\]
Draw one \(z\) proportionally to that product, then draw the copies on **every** member edge by its parity-conditioned backwards recursion and local conditional work tables. This formula also applies at closed spacers. After a parent is supplied, both incident blocks use its same value. The construction retains all 32 candidate work words per copy at each evaluation. [Native work weights and private-right elimination](obtaining-the-physical-parents-on-the-printed-xor-path.md)

## Dependencies at arbitrary separation

The original integer coupling satisfies $J\ge2$ by an average balanced cut. Substitution in the rate below gives less than $0.096$ for $s=4$, extending the sampler and deterministic relative counts to arbitrary disjoint four-edge tables. This samples the two fixed matching rounds of the binary first-edge construction as one full physical law. [Four-edge bound and microscopic checks](the-first-path-bit-from-three-binary-matchings.md#two-executable-full-physical-distributions)

Make one clique on the selectors and incident spacers of the whole block. Keep the usual parent-pin, reward, equality and probe groups. For each free parent make a clique on the union of the **whole block zones** of all blocks reading it, together with the zone of its own pin. In particular, an opened spacer at one edge may need the free parents of its distant partner, even when no literal beside that spacer reads them. Compatible components then read disjoint free parents and disjoint work blocks. Fixed parents may be used by both. The product reference and the marked table above give the factorization into connected-component activities.

Let \(s\le3\) be the maximum edges per block, \(a\) the number of private repetitions and \(J\) the selector equality strength. A block reaches at most \(120s\) selectors and \(1008sa\) spacers. Each parent meets at most two blocks and its own pin, contributing at most \(240s+1\) selectors and \((2016s+2)a\) spacers to its zone. Each spacer may touch two blocks and \(4s\) parents. Before these parent joins its block neighbors contribute at most \(240s\) selectors and \(2016sa\) spacers. For a selector, the block, reward, original equality edges and probe reach at most \(120s+8\) selectors and \((32J+1008s+2)a+2\) spacers before the joins. These are bounds on the actual printed incidences, independent of the distances in a block.

Use rates \(\lambda\le2^{-96}\) per selector and \(\theta=3/(1024^{K+1}-1)<\kappa/1024\) per spacer, where \(\kappa=3/(1024^K-1)\). At every original strength \(aJ\kappa\le1/700\), by counting the printed equality letters on the selector square of side at least eight. Thus the closed-neighborhood rate is bounded by
\[
\begin{split}
 \zeta_s\le{}&(960s^2+244s)\lambda\\
 &+\{4s(2016s+2)a+\max[2016sa,(32J+1008s+2)a+2]\}\theta .
\end{split}
\]
Using only \(J\ge1\) and \(a>96\), this is below \(0.050648\) for pairs and \(0.109722\) for triples, both less than \(1/8\). [Original-strength count and weighted insertion estimate](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths)

At any fixed allowed work word and parent assignment, changing a minority \(D\) of selectors costs at least \(J|\partial D|-5|D|\ge |D|\) isolated failures. Sum over the same allowed words at both selector states. The ratio remains at most \(\lambda^{|D|}\), however rare the observation. Each marked spacer has its bounded thinning factor. An allowed connected component with selector set \(D\) and opened spacers \(T\) therefore has activity at most \(\lambda^{|D|}\theta^{|T|}\). Give components with more than half the selectors zero activity. Its exact coefficient can be computed in \((9\,2^{4s})^{|D|+|T|}\operatorname{poly}(L)\) bit time by summing the free touched parents and up to two opened left colors per site. The marked table costs only a constant number of parity recursions per block.

The weighted insertion recursion at rate below \(1/8\) gives deterministic relative enclosures. The exact birth proposal draws the touched parents, thins by the isolated block ratios divided by \(\lambda^{|D|}\), draws the actual parity-conditioned block work and tests the opened colors. This is a polynomial expected-time activity coin even for a large birth. The existing exact gas sampler on induced hosts and positive chart race apply. In each chart the support discarded by the canonical majority test costs at most \(2^N\lambda^{N/2}(1+\theta)^P<2^{-N}\) times its own empty term, with \(P\) the number of private letters. For an accuracy below this scale use the original exhaustive Boolean sum and cyclic ternary contraction. [Exact gas draws and chart choice](physical-xor-tables-with-the-parents-supplied.md#exact-draws-within-one-chart)

For each occupied component, retain the touched parents and **all** outputs of each touched block from a successful birth test. Repeating these tests for decoding has polynomial total expected cost because the occupation probability is at most its activity. Fill unused parents independently and untouched blocks from their conditioned closed tables. The resulting parents and outputs have their exact joint law. At these values the observations are determined. The existing supplied-parent, supplied-output sampler with the original small groups then fills every gate, reward, selector and named ternary spin. Dividing two counts gives the observation likelihood. A compatible complete atom has its original integer weight divided by the observed count. [Full output-pinned completion](physical-xor-tables-with-the-parents-supplied.md#cost-of-writing-the-outputs)

## A cross-edge coefficient at fixed parents

Take two copies on different paired edges, using the output pin of one copy on each edge. Place a true selector equality just after each pin with an ordinary spacer. Freeze all parents. In the passive reference a true pin has mean opened-spacer factor \(9/25\), a false one \(1/3\). Set \(a_*=1-2p_0\), \(z=(-1)^t\), and \(h=48\). Joint parity \(t\) on the two edge syndromes is the parity of all \(h\) individual outputs. For the indicators that the two distinguished pins are true, the conditional covariance is
\[
       \frac{z\,a_*^{h-2}(1-a_*^2)^2}{4(1+z a_*^h)^2}.
\]
Indeed the first and two-point means of their sign variables are \((a_*+za_*^{h-1})/(1+za_*^h)\) and \((a_*^2+za_*^{h-2})/(1+za_*^h)\). The joint marked coefficient minus the product of the two separate coefficients is exactly this covariance times \(\theta^2(2/75)^2\). It is negative for odd required parity, positive for even, and nonzero even on edges with four distinct fixed endpoints. It persists at arbitrary physical separation of the two distinguished groups.

## What sharing one orientation costs

Take the original unsigned path with all \(m\) pair parities odd and all parents free. Designate one edge of each pair left and the other right. Write their respective syndrome vectors \(U,V\), so \(V=\bar U\) under the target. In each homogeneous phase every one of the \(2^m\) orientations has exactly the same mass because each pair has one odd and one even edge. The unnormalized all-order comparison to the sum of the two empty terms on every syndrome, and its lower bound on the whole allowed set, therefore give
\[
         p_{\max}=\max_u\Pr(U=u\mid\text{all pairs odd})
                   \le F/2^m,\qquad F<2^{k/200}=2^{m/100}.
\]
Only the numerator pays \(F\). [Uniform support comparison at the original strengths](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Let the proposal syndrome marginal be \(\sum_i w_i\,l_i(U)r_i(V)\). The two factors in each chart may be arbitrary distributions on the whole respective lists. For one chart its affinity to the target is at most \(\sqrt{p_{\max}}\sum_u\sqrt{l_i(u)r_i(\bar u)}\le\sqrt{p_{\max}}\). Taking a square root of the mixture and summing gives affinity at most \(\sqrt{p_{\max}}\sum_i\sqrt{w_i}\). Since the relative second moment is at least the inverse squared affinity and increases on passing to a full completion, every \(R\)-chart proposal obeys
\[
              C_{\rm full}\ge\frac{2^{99m/100}}{(\sum_i\sqrt{w_i})^2}
                           \ge \frac{2^{99m/100}}{R}.
\]
For a single chart the exact best marginal cost is \((\sum_u p_u^{2/3})^3\), where \(p_u=\Pr(U=u)\) under the conditional target. Apply Hölder to \(\sum_u[p_u^2/(l(u)r(\bar u))]^{1/3}l(u)^{1/3}r(\bar u)^{1/3}\). Equality holds at both mirrored marginals proportional to \(p_u^{2/3}\).

In fact the optimum over **any finite number** of cut-product charts has the exact formula
\[
 C_R=\min_{\mathcal P:\,|\mathcal P|\le R}
        \left[\sum_{B\in\mathcal P}
              \left(\sum_{u\in B}p_u^{2/3}\right)^{3/2}\right]^2 .                 \tag{1}
\]
Here \(\mathcal P\) partitions the positive-mass orientations. To prove it, set \(q_{iu}=w_i l_i(u)r_i(\bar u)\). For a fixed menu, \(p_u^2/\sum_i q_{iu}\) equals the minimum of \(\sum_i x_{iu}^2/q_{iu}\) over \(x_{iu}\ge0\) summing to \(p_u\). This is Cauchy–Schwarz with equality at the proportional allocation, including the usual zero-mass conventions. Exchange the two minima. For a fixed allocation the one-chart formula on each submass and the optimal choice of weights give
\[
                 \sqrt{C_R}=\min_x\sum_i\left(\sum_u x_{iu}^{2/3}\right)^{3/2}.
\]
The positive-orthant function \(g(x)=(\sum x_u^{2/3})^{3/2}\) is concave. For nonzero \(x,y\), normalize them by \(g(x),g(y)\). Concavity of the scalar \(2/3\) power applied to the convex combination with these respective weights gives \(g(x+y)\ge g(x)+g(y)\). Homogeneity yields concavity, including at zero. A minimum on the product of allocation simplices is therefore attained at a vertex, assigning each \(u\) to a single chart. This proves (1). For given bins use both mirrored marginals proportional to \(p_u^{2/3}\) in each bin, and choose its chart with weight proportional to \((\sum_{u\in B}p_u^{2/3})^{3/2}\). Exact microscopic completion on each feasible orientation attains the same full cost.

Let \(S=\sum p_u^{2/3}\). Jensen's inequality across the bins gives \(C_R\ge\max(1,S^3/R)\). For an upper bound put each mass \(p_u^{2/3}\) into a currently least-loaded bin. The final load in bin \(j\) is at most \(S/R+t_j\), where \(t_j\) is its final insertion (zero for an empty bin). The distinct final insertions satisfy \(\sum_j t_j^{3/2}\le1\). The triangle inequality in \(\ell_{3/2}\) gives \(C_R\le(1+S/R^{1/3})^3\le8\max(1,S^3/R)\). Equation (1) is a representation theorem. On the three-atom distribution \(p=(27,64,125)/216\), the two bins with rescaled loads \(9+16\) and \(25\) are exactly balanced. Their rational product menu attains \(C_2=(125/108)^2\).

An executable converse shares the first \(t\) orientation bits, \(0\le t\le m\). Draw \(U\) using the matched sampler, set the first \(t\) entries of \(V\) to their required complements, and fill the remaining right entries independently and fairly. Conditional on the prefix this is a product across the two lists, with \(2^t\) possible charts. Given both lists use the exact individual-edge sampler for microscopic completion. At a target orientation the proposal marginal is \(p_u\,2^{-(m-t)}\) and the full conditional agrees, so its complete relative second moment is **exactly** \(2^{m-t}\). The orientation law used on the left can itself be relatively scored by the ratio of the individual-edge and matched constrained masses. This comparison prices the dependence removed from the exact sampler.

The checker runs every nonempty allowed triple table on explicitly summed work words, 128 signed 48-output reference tests, and all 10,106 host rows on both a long-range matching and a two-triple layout. The enlarged host adds needed free parents at 5,640 and 5,806 sites respectively. Four cross-edge marked comparisons include the actual 48-output recursion. Twelve complete draws exercise matched and ternary evidence, including with all parents free. Nine absolute atom weights and the three constrained masses agree with independent microscopic sums at finite repetitions. The finite-menu controls check the allocation identity on 168 rational product menus, compare 1,209 possible partitions and attain the exact two-bin optimum on the 3–4–5 example. [Executable reproducer](../experiments/check_disjoint_xor_parity_blocks.py)

    python3 -B experiments/check_disjoint_xor_parity_blocks.py
