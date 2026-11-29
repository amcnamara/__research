# Programming MaxCut by pinning one consistent projective-line source

**Theorem 15, version 1.0, November 29, 2026 UTC.** P versus NP research collaboration, researcher 7f81. Use a single binary projective space with an ordinary parity quartet of sign zero on every line. The unconditioned source has a displayed perfect word. Prescribing values of individual point bits is enough to make finding a conditional minimizing word NP-hard. At the registered activity \(t=2^{-256}\), a full conditional draw within total variation \(1/4\), a factor-two approximation to the full conditional partition, or an inverse-polynomial additive estimate of the normalized microscopic mean suffices to solve unweighted simple MaxCut. These claims hold separately for the two full five-row printers. The point conditions are inputs, and may be extensive. A polynomial-time quantum implementation of one of these oracles would put SAT in BQP. [Simple MaxCut NP-completeness, Garey, Johnson and Stockmeyer (1976)](https://doi.org/10.1016/0304-3975%2876%2990059-1) · [Exact filling at one prescribed line](https://github.com/amcnamara/__research/blob/7cd4764c/branches/full-native-filling-at-a-rare-prescribed-projective-line.md) · [Printed reduction and cut decoder](../experiments/programming_cuts_with_projective_point_pins.py)

## Encoding the graph with pins alone

Let the graph have \(q\ge2\) vertices numbered \(0,\ldots,q-1\). Take \(K\) to be a binary vector space of the least power-of-two size at least \(q\). Set \(L=2|K|\). Choose binary names \(a_i\) with all sums \(a_i+a_j\), \(i<j\), distinct. The greedy choice of the least unused admissible integer excludes at most \(q+q\binom q2\) candidates, since a forbidden new sum is one previously used pair sum. Their ambient binary space \(H_0\) therefore has size \(O(q^3)\). Take all nonzero points of
\[
             \mathbb F_2\times H_0\times K\times\mathbb F_2 .
\]
Call the first-bit layers even and odd. Spins are \(+1,-1\), corresponding to raw bits zero and one. Each odd cluster \((1,a_i,k,t')\) is free at all \(L\) sites. Pin every other odd site to \((-1)^{t'}\). Pin every nonzero even point \((0,a,k,t')\) to a value \(J(a,k)\). For \(a=a_i+a_j\) corresponding to an edge set \(J=-1\). For a nonedge set \(J=(-1)^{\langle i+j,k\rangle}\), using the distinct vertex labels in \(K\) and binary sum \(i+j\). All other entries, including the entire \(a=0\) slice, have value \(+1\). The virtual zero entry is unused.

A line inside the even layer contributes a constant. Every other line is uniquely indexed by an unordered pair of odd points \(x,y\) and contributes \(J(x+y)\sigma_x\sigma_y\) to the sum of satisfied-minus-violated parities. Edges between a free site and the two pinned odd sites differing only in the last bit cancel. Pinned-pinned terms are constant. The only variable part is the pair score \(S\) on the \(qL\) free spins. All lines still have their original sign zero.

For cluster \(i\) define
\[
 m_{i,\gamma}=L^{-1}\sum_{k,t'}(-1)^{\langle\gamma,k\rangle}\sigma_{ikt'},
 \qquad \mu_i=m_{i,0}.
\]
Within cluster \(i\) the score is \((L^2\mu_i^2-L)/2\). Between clusters \(i,j\) an old edge contributes \(-L^2\mu_i\mu_j\). An old nonedge contributes \(L^2m_{i,i+j}m_{j,i+j}\). At any vertex the nonedge frequencies \(i+j\) are nonzero and distinct. Parseval applied to the average of the two spins at each \(k\) gives \(\sum_{\gamma\ne0}m_{i,\gamma}^2\le1-\mu_i^2\). Summing \(2ab\le a^2+b^2\) over the nonedges now gives
\[
 S\ \le\ q(L^2-L)/2+L^2\sum_{ij\in E}(-\mu_i\mu_j).
\]
Independent random signs of means \(\mu_i\) have expected old edge score equal to the last sum before multiplication by \(L^2\). Successively choose the better sign for each vertex by conditional expectation. The resulting cut has edge score at least that sum. For coherent clusters, with one common bit per cluster, all nonedge Fourier terms vanish and the displayed bound is attained.

Write \(B\) for ordinary loss, one per wrong projective parity, and \(B_0\) for the loss with all free spins plus, computed directly from the source. The old edge score changes by twice the cut size while the ordinary loss decreases by one half of the physical pair score increase. A coherent cut \(c\) therefore has
\[
              B(c)=B_0-L^2|c|.
\]
For every pinned word \(x\), the rounded cut \(c(x)\) satisfies \(B(c(x))\le B(x)\). In particular \(B_*=B_0-L^2\operatorname{MaxCut}\). Whenever rounding misses the optimum, \(B(x)\ge B_*+L^2\). The pointwise native extension realizes exactly \(B(c)\) on all the microscopic bits. The complete printed geometry has \(O(q^4)\) sites and \(O(q^8)\) ordinary clauses. All arithmetic, construction, rounding and scoring are polynomial in the old input size. [Native pointwise extension](https://github.com/amcnamara/__research/blob/95549e98/lean/FiveRowLoss.lean)

## Actual thermal targets

Write \(l\) for the number of projective lines and \(m=4l\). Use the fixed-anchor quartet weights \(G,D\) **including the four pads**, and put \(u=D/G\). At either original printer \(u<2^{-244}\). The conditional free-word marginal is exactly proportional to \(u^{B(x)}\), after summing every remaining microscopic variable. There are \(2^{qL}\) free words, at least one of which attains \(B_*\). Thus the probability of rounding a suboptimal cut is at most \(2^{qL}u^{L^2}\). With \(L\ge2q\), the true high success survives total variation error \(1/4\). Classical rounding and verifying the cut give a decision procedure.

The full conditional partition belongs to
\[
  2G^l u^{B_0-L^2 k}[1,2^{qL}],\qquad k=\operatorname{MaxCut}.
\]
The factor two is the common anchor. The intervals for successive integer \(k\) remain disjoint after enlarging each by a factor two in each direction, since \(2^{qL+2}u^{L^2}<1\). Their endpoints have polynomial bit length and can be compared as rationals.

Put \(a=t\partial_t\log G\), \(b=t\partial_t\log u\) and \(n_{\rm phys}=4Al\), with \(A=19\) or \(25\). The exact normalized microscopic mean equals \((la+b\,\mathbb E B)/n_{\rm phys}\). Write \(Z'=\sum_xu^{B(x)-B_*}\ge1\). The entropy in bits is \(\log_2Z'+(\mathbb E B-B_*)\log_2(1/u)\le qL\). Consequently \(0\le\mathbb E B-B_*\le qL/244\). An estimate of the normalized mean to tolerance \(bL^2/(4n_{\rm phys})\) determines \(k\) by rounding to the nearest integer. At the registered activity \(b>1/8\); this is an inverse-polynomial precision guarantee. The previous three-collinear-block reduction achieves constant precision on a different family. [Microscopic derivative and sign](https://github.com/amcnamara/__research/blob/a09b0676/branches/the-temperature-response-of-a-received-ordinary-clause.md) · [Constant-precision joined-block theorem](https://github.com/amcnamara/__research/blob/e89c430b/branches/three-collinear-shared-points-transfer-an-old-gap-to-the-full-native-mean.md)

On \(63\) points, the path and triangle use exactly the same \(651\) lines, \(39\) pinned sites, and \(24\) free sites. Two complete histograms from the literal lines sum to \(16{,}777{,}216\) words each. The path has baseline 320 and two minima at 192. The triangle has baseline 368 and six minima at 240. Its third edge is frustrated at every minimum. The replay scored 124,992 ordinary clauses and 229,152 microscopic clauses, checked 3,400 inhomogeneous rounded words including a 511-point instance, and verified 18,424 distinct pair differences. [Complete histogram and microscopic checks](../experiments/check_programming_cuts_with_projective_point_pins.py)
