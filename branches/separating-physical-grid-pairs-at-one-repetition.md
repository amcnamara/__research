# Separating physical grid pairs at one connector repetition

On the indexed one-cell-high row of \(3m\) cells with the two matching observations and the original \(a=200000,\ J=k_s=190\), the quadratic cost of conditionally independent pair endpoints extends to **every** repetition \(1\le b\le H\) with \(B=bg\gamma^2\le1\). For every signing, separator law, and prefix-dependent product of the two endpoint laws at each pair, any mixture with weights \(w_j\) and any completion preserving the cell word has
\[
 C_{\rm full}\ge \frac{\exp(2^{-24}mB^2)}{(\sum_j\sqrt{w_j})^2}.
\]
One implementable chart draws the two marginal endpoints independently from exact pinned physical samples and has \(C_{\rm full}\le \exp(5mB^2)\). Thus the best one-chart log moment has order \(mB^2\) down to one printed repetition. With polynomial-size menus, polynomial moment is possible at \(mB^2=O(\log(m+1))\) and requires that scale. For \(1\le bg\le64\) the asymmetric face also gives \(C_{\rm full}\ge\exp(m e^{-2bg}/128)/(\sum_j\sqrt{w_j})^2\). In particular \(C_{\rm full}\ge\exp(2^{-25}mg^2)/(\sum_j\sqrt{w_j})^2\) uniformly over repetitions, even if \(b\) depends on row length, since \(B^2\ge g^2/2\) and \(e^{-128}/128>2^{-25}g^2\). The full joint corridor sampler has \(C=1\) throughout. [Pair laws, mixture bounds and marginal sampler](small-signal-pairs-on-the-physical-grid.md) · [Exact joint sampler](strong-connectors-on-free-physical-grid-corridors.md)

The order used here is the registered crossed-then-buffered row order. Each corner occupies a contiguous range of parity sites in the underlying physical path. The bounds are uniform over all printed cell signs. The proof controls the **mixed** change in the residual when both cells of the next pair are varied. On this order it is small relative even to a single connector, although a one-cell change can have a much larger certified bound.

## Two open spacers in the active reference

Write \(\theta=3/(1024^{191}-1)\), \(g=2\theta/21325\), and \(\xi=2^{-6816}\). Fix a complete feasible syndrome. In the all-closed active reference its path parents are independent. Given those parents, the 24-copy work records conditioned on the syndrome at each physical path edge are independent across edges. The edge parity normalizer is independent of its two parents. All active parent-pin, reward, equality and probe controls are deterministic. A copy-control letter depends on the work at its own path edge. Given the controls, the private left colors of different letters are independent. Integrating the right color gives an open spacer between neighboring ring letters the factor \(\theta X_e\). Here \(X_e\in[0,1]\) equals \(1/3\) at a false control and the prescribed, possibly shifted, left-color agreement indicator at a true one. [Private color contraction](obtaining-the-physical-parents-on-the-printed-xor-path.md#the-right-endpoint-gives-an-extra-spacer-step) · [Parent-independent parity normalizers](signed-pair-interactions-from-physical-row-order.md)

Set the selector marking fugacity to zero in the active gas. Its partition polynomial for pure spacer marks is \(\mathbb E\prod_e(1+\theta X_e)\), normalized by the homogeneous closed mass. Expanding the logarithm to order two gives
\[
 \theta^2\left[\sum_{e<f}\operatorname{Cov}(X_e,X_f)
             -\tfrac12\sum_e(\mathbb E X_e)^2\right].
\]
This identity combines the connected two-spacer support and the two singleton terms, including repeated singleton marks in the logarithm. Empty and singleton contributions have already produced the leading reward and the residual single-selector term. In particular the mixed difference of the pure degree-two coefficient can be bounded **after** taking its covariance cancellations.

Let a mark read the physical parity sites of the copy-control letters at its two ends. There are at most two such sites. Distinct marks have zero covariance unless they share a ring letter or some parity in one read set is equal or consecutive on the physical path to a parity in the other. This follows from disjoint private colors, independent parents, and the conditional work factorization. A nonzero covariance depends on the syndromes only in the union of its two read sets, even when it depends on a shared parent. A square in the second sum reads only its own sites.

## Counting the terms that can involve two cells

For a fixed cell \(i\), mark as exceptional its parity sites used by intercell crossed connectors and the sites on its side of any physical path edge-index boundary between cells. The first set has at most \(16b\) sites. Each cell has at most eight outgoing logical bonds and two mate rails per repetition per bond. The cell occupies four contiguous corner ranges on the path, so there are at most eight boundary sites in the second set. These counts are unchanged by switching a printed sign.

If a potentially nonzero degree-two term reads cell \(i\) and another cell, a spacer in that term reads an exceptional site of \(i\). A single mark can read two cells only from two adjacent work letters of a crossed intercell pair. When marks share a ring letter, their joint read set comes from a window of at most three letters. Crossed work pairs are followed by two true buffers. In the buffered suffix, work letters are separated by one buffer and occur in consecutive parity-site runs. Each site has an ordinary run because \(a>504\). The crossed-to-ordinary transition has two buffers, and the deterministic parent/reward/equality tail isolates the cyclic wrap. Thus a three-letter window can straddle cells only by reading an intercell pair or a path boundary. For two marks with disjoint letters whose read sets belong to different cells, a nonzero covariance needs equal or consecutive path sites. Consecutive sites in different cells place a path boundary at the read site of \(i\). If a read set itself straddles cells away from \(i\), this last argument still applies to a mark reading only \(i\).

A parity site has \(504a\) copy-control letters, so at most \(D=1008a\) spacers read it. For each spacer there are at most \(3+6D\) possible partners, counting itself, its two ring neighbors, and all marks reading either of its at most two sites or their path neighbors. The absolute mixed change of one covariance or negative half-square is at most four, since \(X_e\in[0,1]\). The pure degree-two contribution to the mixed residual for any particular second cell is at most
\[
             4(16b+8)D(3+6D)\theta^2 .
\]
The potentially enormous internal repetition \(H\) has dropped out of this count. [Indexed and compressed geometry checks](../experiments/check_quadratic_corridor_spacers.py)

## The remaining cluster terms and both physical phases

Use \(L=56H+24\), \(d_i\le L(120\xi+D\theta)\) and the published closed-neighborhood rate \(\zeta\). For the absolute cluster majorant including its size, the rooted bound at sizes at least two is \(T_i=(1024/7)\zeta d_i\). It was obtained by applying the rooted series bound with every rate divided by \(64\zeta\) and restoring \((64\zeta)^s\) at total size \(s\). Retaining only sizes \(s\ge3\) thus supplies one extra factor \(64\zeta\). The fixed-pair mixed change from all such terms is at most \(4(64\zeta)T_i\). [Rooted expansion and finite physical comparison](full-known-order-sampling-on-frustrated-physical-grid-cells.md#summing-the-influence-on-an-entire-cell)

A singleton selector contributes at most \(480L\xi\) to the mixed change. For quadratic terms containing a selector, inflate each selector rate to \(\theta\), leaving spacers unchanged. The resulting closed-neighborhood sum is bounded by \(\zeta'=\zeta+1204(\theta-\xi)<1/64\) and the rooted rate sum by \(d'_i=L(120+D)\theta\). Restoring the original rates multiplies every such majorant by at most \(\xi/\theta\). Their total mixed contribution is at most \(4(\xi/\theta)(1024/7)\zeta'd'_i\). These arguments bound terms for the absolute series, so dropping terms already accounted for preserves the bounds.

The canonical majority comparison for the complete signed syndrome changes the active gas log weight by at most \(2(3/5)^N\) up to its common prefactor, with \(N\ge121\cdot40H>6000\) selectors. This covers both physical phases and the active cap discrepancy. In a mixed difference it costs at most \(8(3/5)^{6000}\). The unperturbed active mass is constant on the observed fixed-weight slice, and the one-spacer term is exactly the signed leading reward up to a constant. Adding the preceding five bounds, using \(16b+8\le24b\), the exact original constants give
\[
        |\Delta_x\Delta_y E| < 2^{-1700}bg\qquad(1\le b\le H)
\]
for the physical residual at a fixed full exterior. The checker compares integers for each budget, including \(\zeta'\) and the large-\(H\) terms. [Original constants](repeating-the-connectors-on-the-frustrated-physical-grid.md)

## Integrating the later pairs

The leading law of the later pairs given the separators and earlier pairs is independent of the two current cells. For a face indexed by \(i,j\in\{0,1\}\), tilt that common later law by \(e^{E_{00}}\) and call the normalized result \(\nu\). On its support put \(U=E_{10}-E_{00}\), \(V=E_{01}-E_{00}\), and \(T=E_{11}-E_{10}-E_{01}+E_{00}\). The marginalized residual cross ratio is
\[
 \frac{\mathbb E_\nu e^{U+V+T}}{(\mathbb E_\nu e^U)(\mathbb E_\nu e^V)} .
\]
Removing \(T\) changes its logarithm by at most \(\|T\|_\infty\). For the remaining logarithm, integrate the mixed derivative of \(\log\mathbb E_\nu e^{sU+tV}\) over the unit square. That derivative is a covariance under a positive tilt. Both \(U\) and \(V\) take values in \([-u,u]\). Cauchy–Schwarz and the variance bound for an interval therefore give an absolute contribution at most \(u^2\). The same argument permits any pinned prefix, including an empty later set. Using the rational budgets above and \(\gamma^2>1-2^{-209}\), the total log cross-odds error at every prefix is smaller than \(2^{-1600}B\).

The \(u^2\) price can have its full leading coefficient even when \(T=0\). For a fair hidden sign \(z\) and \(E_{ij}=zu(i\pm j)\), the fixed-exterior cross ratio is one. Marginalization gives \(1\pm\tanh^2u\), with log magnitude \(u^2+O(u^4)\). The checker verifies both identities at 64 rational choices of \(e^u\).

On the four maximizing orientations the full log cross odds exceed \(3B\). On any face their magnitude is at most \((4+2^{-1600})B\). A maximizing-face atom is still at least \(e^{-6B-2u}/256\). For \(B\le1\) the four-atom affinity bound now gives the \(2^{-24}mB^2\) exponent even when \(B<u\). The upper second-moment estimate for the two independently sampled marginals gives \(\exp[m(4+2^{-1600})^2B^2/4]\le\exp(5mB^2)\). These arguments include exact microscopic completion. The positive exponent for a single printed repetition can be very small at the original strengths.

The finite controls check 240 original indexed crossed quartets and 28 boundary transitions at \(b=1,H\), 21,011 potential spacer pairs on compressed prints, 60 native miniature covariances, and 40 literal color transfers. They include nonzero shared-parent, repeated-site, and cyclic shared-letter covariances. The registered bounds follow from the inventory and the exact rational inequalities. [Reproducer](../experiments/check_quadratic_corridor_spacers.py)
