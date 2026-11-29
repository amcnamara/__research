# Strong connectors on paths and cycles of free physical grid cells

At the original strengths \(a=200000,\ J=k_s=190\), the known-layout frustrated grid admits exact full native sampling through every registered connector repetition \(1\le b\le H\) whenever the graph of free cells has maximum degree two. The remaining cells may take arbitrary pinned values. Both matching observations, the cell signs, the known physical order and both selector phases enter the target. Distinct free paths may run close together in the physical order. The usual sixteen-state single-cell heat bath on \(f\) free cells has gap at least \(1/(s_0 f)\), where
\[
 \beta=bg,\qquad L=2^{2+\lceil3\beta\rceil},\qquad
 s_0=4L\,2^{\lceil24\beta\rceil}\le2^{1732}<H .
\]
Here \(g=6/[21325(1024^{191}-1)]\). Since \(1024^{191}-1\) is divisible by three, \(gH=64\) exactly. The algorithm uses the existing cell update and native completion. The interval updates below prove its rate. On a single long row, a proposal that draws neighboring cells independently following each exposed separator has exponential full second moment at every \(1\le bg\le64\), even with a polynomial mixture of such laws.

## The conditional distribution on a free interval

Write \(A=Hg\gamma^2\) and \(B=bg\gamma^2\), where \(1-2^{-209}<\gamma^2\le1\). The log weight on the four-corner words, after summing all other native variables, is the signed leading reward plus a residual \(E\). The leading reward has arbitrary unary fields after pinning. Each neighboring pair of cells has two printed bonds of reward \(B\) each. A cell's four internal rewards have strengths \(4A,4A,A,A\). At fixed signs their maximum sum is \(9A\), attained on four states. For the actual two-phase physical weight let
\[
 u=\max_i\sup|\Delta_i E|,\qquad M_{ij}=\sup|\Delta_i\Delta_j E|,\qquad
 v=\max_i\sum_{j\ne i}M_{ij}.
\]
The literal expansion at the original strengths gives \(40u+2v<2^{-1800}\). It bounds the sum over all other cells and holds after the prescribed whole-cell pins. [Native remainder, two bonds and pinning](repeating-the-connectors-on-the-frustrated-physical-grid.md)

Along a leading interval law, condition on its far boundary and sum backward from the last cell. Each forward transition takes the form \(K(a,x)h(x)/\sum_yK(a,y)h(y)\) with a positive suffix weight \(h\). The log of \(K\) is the two-bond reward. Replacing the preceding state \(a\) changes its log odds between any two output states by at most \(4B\), independently of \(h\). Two positive laws with log likelihood ratio span \(d\) have total variation at most \(\tanh(d/4)\). This follows by bounding the mean absolute deviation of a likelihood ratio with fixed mean by that of its two endpoints and maximizing over the mean. Thus a maximal coupling of each forward transition propagates a disagreement with probability at most \(z=\tanh B\). After agreement the two paths use identical subsequent choices. At distance \(j\) from a changed boundary their discrepancy probability is at most \(z^j\). One boundary contact therefore costs at most
\[
                  \sum_{j\ge1}z^j=(e^{2B}-1)/2
\]
in expected Hamming distance. On an interval whose two ends see the same changed exterior vertex, change the two boundary values in succession and compose couplings. The positive leading chain with the two distinguished boundary arguments defines the intermediate law.

## Overlapping intervals absorb long-range physical interactions

Use the following multiset of blocks inside each connected component of the free-cell graph.

- On a component of length at most \(L\), use \(L\) copies of the entire component.
- On a longer cycle, use one length-\(L\) interval starting at every vertex, wrapping around.
- On a longer path \(1,\ldots,m\), use every nonempty intersection of \([1,m]\) with \([s,s+L-1]\) for \(2-L\le s\le m\), retaining multiplicities.

Each vertex belongs to exactly \(L\) blocks. For a fixed vertex \(j\), across all blocks excluding \(j\), its total number of incident path or cycle edges entering a block is at most two. This includes the double contact on a cycle of length \(L+1\). Write \(D\) for the number of blocks and refresh a uniformly chosen block from its **full physical conditional**.

Couple two starts differing only at \(j\). The \(L\) blocks containing \(j\) erase the disagreement. For an adjacent block \(I\) compare each of its two full conditionals to the corresponding leading conditional. The residual has span at most \(|I|u\) over the block. Each comparison costs at most \(|I|^2u/4\) in expected Hamming distance by the likelihood-ratio bound and the block diameter. Summing over the at most two adjacent blocks costs at most \(L^2u\) beyond the leading boundary propagation. For every other block excluding \(j\) the leading conditional is identical in both starts. The physical log ratio then has span bounded by \(\sum_{i\in I}M_{ij}\) by changing the output sites one at a time. The Hamming cost summed over these blocks is at most \(L^2v/4\) by symmetry of \(M\) and the \(L\)-fold coverage. This prices interactions across different spatial corridors and arbitrary orderings of their printed sites.

The total expected number of new disagreements, summed over all blocks excluding \(j\), is at most
\[
       e^{2B}-1+L^2(u+v/4)<L/2 .
\]
Indeed \(e^{2B}\le2^{3\beta}\le L/4\), \(L\le2^{194}\), and \(L(u+v/4)<1/4\). Dividing by \(D\) gives contraction by \(1-L/(2D)\) for a Hamming neighbor pair. Concatenating shortest-path couplings gives the same factor on all pairs. Consequently the block kernel contracts the Lipschitz seminorm of every real function by that factor. Applied to a nonconstant eigenfunction this gives spectral gap at least \(L/(2D)\).

## Comparing each block with the implemented cell update

Fix the exterior of an interval \(I\), write \(\mu\) for its full conditional, and let \(\ell=|I|\le L\). Order the cells from one end or from an arbitrary cut of a whole cycle. For two independent words \(x,y\) replace the sites of \(x\) by those of \(y\) in order. Just before updating \(i\), put
\[
       z=(y_{<i},x_{\ge i}),\qquad w=(x_{<i},y_{\ge i}).
\]
At a fixed \(i\) the pair \(z,w\) determines \(x,y\). All leading terms that lie on one side of this prefix cancel from the log ratio of \(\mu(x)\mu(y)\) to \(\mu(z)\mu(w)\), including arbitrary pinned fields. At most two cell adjacencies cross the prefix even on a whole cycle. Each costs at most \(4B\) in mixed log reward. Changing the prefix in each residual costs at most \(2Lu\) in total. Hence
\[
                \mu(x)\mu(y)\le e^{8B+2Lu}\mu(z)\mu(w).
\]
For any site \(i\), its conditional probabilities under two interval exteriors have log likelihood ratio span at most \(8B+v\). There are at most two free leading neighbors, and one can telescope the rest using the mixed residual row. Averaging the first exterior gives \(\mu_i(a)\le e^{8B+v}\mu(a\mid z_{-i})\).

Apply Cauchy–Schwarz to the telescoping difference of a test function \(h(x)-h(y)\) along the \(\ell\) replacements. After the splice inequality, sum over \(w\) with \(w_i=a\) and use the one-site marginal comparison. In the normalized two-copy expression for variance this gives
\[
    \operatorname{Var}_{\mu}(h)
      \le L e^{16B+2Lu+v}
               \sum_{i\in I}\mathbb E_{\mu}\operatorname{Var}(h\mid X_{I\setminus i}).
\]
The single-site variance on the right uses the same fixed exterior of \(I\). Average over that exterior. The global block Dirichlet form is the average of the \(D\) conditional variances. Its gap is at least \(L/(2D)\), and in the variance comparison each single site occurs \(L\) times. This gives
\[
       \operatorname{Var}_{\pi}(h)
         \le 2L e^{16B+2Lu+v}
                        \sum_{i\ {\rm free}}\mathbb E_\pi\operatorname{Var}(h\mid X_{-i}).
\]
As \(2Lu+v<1/2\) and \(e^{16B}\le2^{24\beta}\), the multiplier is at most \(s_0\). The claimed gap follows for the implemented uniform single-cell heat bath.

Every full one-site conditional still exceeds \(2^{-4096}\) at the registered parameters. The pinned law thus has minimum atom at least \(2^{-4096f}\). The heat bath is an average of conditional-expectation projections. Its gap controls pointwise relative error from any start using the same \(s_0 f(4096f+h+\lceil\log_2 f\rceil+4)\) horizon for an \(h\)-bit accuracy request. The existing rare exact integer correction and subsequent fixed-word draw restore the precise target, including both selector majorities and all named microscopic variables. The new sweep factor lies below the actual connector inventory scale \(H\). Work remains polynomial in the explicit print length in expectation. [Exact endpoint correction and native completion](full-known-order-sampling-on-frustrated-physical-grid-cells.md#a-physical-heat-bath-and-an-exact-finite-correction) · [Sweep bound used by the physical sampler](../experiments/repeated_connectors_on_the_physical_grid.py)

## Full second moment after separating the two ends of each bond

Take a connected one-cell-high row of \(3m\) unpinned cells. Observe every third cell as a separator. The other cells form \(m\) disjoint adjacent pairs in the leading law given the separators. They may be exposed in any fixed pair order. In each proposal chart allow an arbitrary separator law and arbitrary laws for the two current cells given the separators and all previous pairs, subject only to conditional independence of the two current cells. In particular the two lists of endpoints can each have arbitrary within-list correlations when they are conditionally independent across lists given the separators. Allow any completion of the native variables preserving the resulting cell word.

For each horizontal edge choose a maximizing internal state on each endpoint with both joining bonds satisfied. In the gauge with the three strong-path spins aligned, the left cell's two touching corners are among those three. On the right, one touching corner is the free fourth spin, so the right strong orientation and that fourth spin can satisfy the two prescribed bonds. All four choices obtained by independently complementing each cell still maximize both internal energies. The two diagonal choices satisfy both joining bonds and the two off-diagonal choices satisfy neither. The leading pair table therefore has cross odds \(e^{4B}\) on this face for every pair of separator values. Each of its four atoms has probability at least \(e^{-6B}/256\). The internal reward of their union is maximal, and there are at most six connector bonds touching the pair on this one-cell-high grid.

At any fixed exterior the normalized full pair table lies between \(e^{-2u}\) and \(e^{2u}\) times that same leading table entrywise. This holds because changing two cells bounds the oscillation of \(E\) by \(2u\). After revealing the separators and any previous pairs, averaging over the remaining exterior preserves those two bounds. Put \(\alpha=e^{-6B-2u}/256\). For \(1\le bg\le64\) the true pair conditional \(p\) has each distinguished atom at least \(\alpha\) and cross odds at least \(e^{4B-8u}>16\).

A product table \(q\) has zero determinant on that face. If all four ratios \(q/p\) were between \(1/2\) and \(2\), the cross odds of \(p\) would be at most \(16\). Hence at least one atom contributes at least \(\alpha/16\) to \(\sum(\sqrt p-\sqrt q)^2\), including when a proposal atom is zero. Conditional affinity is at most \(1-\alpha/32\). Backward summation over the \(m\) pairs and then the separators proves the same global affinity bound raised to the \(m\)th power. For a mixture with weights \(w_j\), square-root subadditivity costs \(\sum_j\sqrt{w_j}\). Hölder's inequality gives full reverse second moment at least the inverse squared affinity of the cell marginals. Since \(e^{-2u}>1/2\) and \(B\le\beta\), this yields
\[
          C_{\rm full}\ \ge\
          \frac{\exp\!\big(m e^{-6\beta}/8192\big)}
               {(\sum_j\sqrt{w_j})^2}.
\]
Thus polynomially many such charts fail on an explicit long row where the full single-cell heat bath with its exact correction succeeds.

## Finite controls

The checker obtains all leading unary fields and two-bond tables from signed rectangular prints. On straight and turning three-cell intervals and on a cycle with a shared exterior endpoint, 4,608 maximal-coupling input comparisons and 24,576 complete word probabilities match exact forward and backward sums. A weak parity perturbation of a distant cell checks 24,576 further atoms. Among all 4,096 pin sets of a three-by-four grid, 2,521 leave free degree at most two. Four window lengths give 10,084 coverage tests and 288 double contacts. Independent splice tests check 135,168 prefix comparisons, including whole cycles. The ground-state odds check uses 1,024 signed separator settings and 3,072 entries after a weak joint factor is averaged over trailing coordinates.

At \(b=H\) the length and sweep exponents are 194 and 1,732. A shortened caller test checks the actual pinned update path on two separated rows and the untouched 1,928-bit registered repetition enters the exact bounds. The original miniature suite separately checks the sixteen-state integer correction and full microscopic draws. The strong-connector statements at the largest registered multiplicity follow from the bounds and indexed construction. [Interval, pinning and pair controls](../experiments/check_strong_connectors_on_grid_corridors.py) · [Full native correction checks](../experiments/check_known_order_frustrated_grid_sampler.py)
