# Independent face biases on the neutral physical grid

On a connected square grid, each feasible set of edge parities is specified by its bounded-face bits and a particular join for the prescribed odd vertices \(T\). Let \(P\) be the true distribution of those face bits after summing the microscopic variables. Color adjacent bounded faces black and white. There are fixed admissible compiler strengths and a legal private row order for which **even the product of the exact joint law of all black faces and the exact joint law of all white faces has exponential reverse second moment**. The assertion holds simultaneously for all feasible \(T\), including extensive demands. Every proposed orientation can satisfy every grid constraint and receive its exact microscopic completion. [Physical grid law and exact joint sampler](physical-sampling-with-neutral-square-face-coordinates.md)

More generally, split the face coordinates into two sets. Let \(h\) count the marked interior edges, defined below, whose two incident face bits lie on opposite sides. Write \(Q=\sum_i w_i A_i\otimes B_i\), where each side's law is arbitrary and may depend on the entire printed instance. At all sufficiently large sizes the full normalized second moment satisfies
\[
 C(P_{\rm full},Q_{\rm full})=\sum_x \frac{P_{\rm full}(x)^2}{Q_{\rm full}(x)}
 \ \ge\ \frac{(1-\kappa^2)^{-h}}{(\sum_i\sqrt{w_i})^2},
 \qquad
 \kappa=\frac{d\theta}{36},\quad d=\frac{2}{21325},\quad
 \theta=\frac{3}{1024^{K+1}-1}.
 \tag{1}
\]
The denominator is at most the number of mixture components. In particular this covers every product of biased individual face bits, including the exact one-face marginals. The constant \(\kappa>0\) can be extremely small. It is independent of the grid and the demand at the fixed strengths. Missing target support gives infinite moment.

## Two face flips at one marked edge

Use the buffered private order that switches all 24 copies of the first physical rail of the top edge of every face in one checkerboard class. On the \(r\)-by-\(s\) rectangle of vertices, put \(H=r-1,\ W=s-1\) and use the class containing the top left face. For each selected face below the top row, pair it with the face directly above. These pairs are disjoint. Either member has just one marked edge on its boundary, the edge shared with its partner. The number of pairs is
\[
 h_{\rm all}=\lceil HW/2\rceil-\lceil W/2\rceil.
\]
Writing \(X,Y\) for the ordinary bits of the two faces, the orientation on that edge is \(s_e\oplus X\oplus Y\), with \(s_e\) the corresponding bit of the particular join. Both choices of the origin convention are allowed. Flipping either face changes eight physical path parities, four each way, and changes exactly this marked rail. All other marked rails keep their original values. [Layout, switched controls and uniform fixed-word estimate](uniform-feasible-joins-on-the-neutral-physical-grid.md)

For an even-by-even torus of side lengths at least four, omit the usual last face and keep both winding bits. All marked edges give pairs except the one incident to the omitted face. At fixed winding, \({rs}/{2}-1\) pairs remain and \(s_e\) includes the winding offset. Allow any proposal winding probabilities with the stated factorization conditional on winding. Alternatively keep only the \((r-1)s/2\) pairs away from the horizontal winding row. Their signs are independent of winding, so the same bound on their marginal holds with any procedure for filling winding coordinates. [Torus basis and seam conventions](physical-sampling-with-neutral-square-face-coordinates.md#affine-coordinates-for-any-feasible-demand)

Fix all coordinates exterior to one pair. Call an entry of its \(2\)-by-\(2\) probability table favored when its marked rail is odd. A favored entry \(p_f\) and any unfavored entry \(p_u\) differ by one of the two face flips. For both flips the same singleton spacer computation gives log odds \(d\theta\gamma_b\) in chart \(b\), up to an absolute error less than \(d\theta/4\). In fact the closed opposed pairs have equal reference weights. The unswitched singleton term cancels between the four odd-to-even and four even-to-odd changes. The only remaining first-order change is the switched control on the common rail. The bound on the rest uses only the eight changed physical parities and is uniform in the exterior. This reasoning applies to the upper unmarked *face* because its bottom edge carries precisely that rail. [Native spacer coefficient and physical error bounds](uniform-feasible-joins-on-the-neutral-physical-grid.md#controlling-the-rest-of-the-physical-graph)

For clarity, \(\tfrac12<\gamma_b<2\) in both charts. Write \(t=1-2p_b\) with \(p_b=\lambda/(1+\lambda)\) or \(2\lambda/(1+\lambda)^2\). The formula is \(\gamma_b=96\lambda p'_b t^{23}/(1-t^{48})\). For the lower bound, \(1-t^{48}\le96p_b\) and \((\lambda p_b'/p_b)t^{23}\ge[(1-\lambda)/(1+\lambda)](1-4\lambda)^{23}>1/2\). For the upper bound \(1-t^{48}=2p_b\sum_{j=0}^{47}t^j\ge96p_b t^{47}\), \(\lambda p'_b/p_b\le1\), and \(t^{-24}<2\) since \(p_b\le2\lambda\) and \(\lambda\le2^{-96}\). Fix admissible \(a\), take \(J=K\) a large enough multiple of five and then a large enough grid that the stated error bound holds. One choice is \(a=200000,\ J=K=190\). In each canonical chart and after summing charts,
\[
  e^c p_u\le p_f\le 2p_u,\qquad c=d\theta/4 .
  \tag{2}
\]
Indeed the upper log odds are at most \(9d\theta/4<\log 2\). Summing (2) with common unnormalized exterior weights proves the same inequalities after pinning any subset of the other coordinates. In particular they survive revealing any previous complete pairs. On a torus include the relevant winding in the pins if its bit changes the sign.

## Separation across a cut of the face coordinates

For any normalized pair table \(p\) from (2), every entry is at least \(1/9\). Relative to a smallest entry its two neighbors have weight at most two and the diagonally opposite entry at most four. Put \(M_{ij}=\sqrt{p_{ij}}\). The absolute determinant of \(M\) is the difference of the geometric means of the two favored and two unfavored entries. Their ratio is at least \(e^c\), so
\[
       |\det M|\ge (e^c-1)/9\ge c/9=\kappa .
\]
The squared singular values of \(M\) sum to one and have product \((\det M)^2\). Its largest singular value is at most \(\rho=\sqrt{1-\kappa^2}\). The Hellinger affinity \(\sum_{ij}\sqrt{p_{ij}a_i b_j}\) with any product is therefore at most \(\rho\), including products with zero probabilities. This uses the pair-affinity argument already available for defective quartets. Here both local odds gaps arise solely from the physical private row order on a flat feasible grid. [Conditional affinity for a different physical family](paired-boundaries-on-defective-guarded-quartets.md)

Retain the \(h\) pairs separated by the specified cut and expose them in any fixed order. Under \(A_i\otimes B_i\), given the prior pair values of positive proposal probability, the next pair still has independent entries, even if the bits on each entire side are strongly correlated. Under \(P\) its four probabilities satisfy (2). When a pair is appended to a prefix, its conditional affinity multiplies the prefix weight \(\sqrt{P(\mathrm{prefix})Q_i(\mathrm{prefix})}\). Summing gives affinity at most \(\rho^h\) for each component. Revealing winding first costs an initial affinity of at most one. Restoring the omitted coordinates and the microscopic words can only decrease affinity by Cauchy–Schwarz.

The square root of the mixture probability at each output is at most the weighted sum of the component square roots with coefficients \(\sqrt{w_i}\). Thus the full affinity \(A\) is at most \(\rho^h\sum_i\sqrt{w_i}\). Hölder applied to \((P^2/Q)^{1/3}(\sqrt{PQ})^{2/3}=P\) gives \(C\ge A^{-2}\), proving (1). Also \(\|P-Q\|_{\rm TV}\ge1-A\). Each mixture component can even choose its own cut if it separates at least \(h\) pairs. Independent blocks give the same proof for every pair whose two faces belong to different blocks because conditioning prior entries preserves independence of the blocks.

The checkerboard split separates all \(h_{\rm all}\) pairs. An ordinary row-major cut between successive rows of bounded faces separates at least \(\lfloor W/2\rfloor\) pairs. On growing squares this already forces superpolynomial cost for polynomial mixtures across that geometric cut. The bound depends on which coordinates a cut separates. A method that groups both incident faces can retain their local dependence. The exact marked-face sampler takes polynomial expected work on this family. [Joint face sampling](physical-sampling-with-neutral-square-face-coordinates.md)

## Locally measured pure states

Suppose that the two sides output their face words by local measurements of one shared pure state of Schmidt rank \(R\). If its Schmidt coefficients are \(s_j\), the triangle inequality for the measured vectors bounds \(\sqrt{Q(x,y)}\) by \(\sum_j s_j\sqrt{A_j(x)B_j(y)}\). Here \(A_j,B_j\) are the local outcome laws on the two normalized Schmidt vectors. The componentwise product bound gives affinity at most \(\rho^h\sum_j s_j\le\sqrt R\,\rho^h\). Thus (1) holds with denominator \(R\) for this measurement model. A row-major pure matrix-product representation with polynomial bond dimension obeys the same restriction at its row cut. The grid has an efficient joint sampler. This is a resource bound on generating the two sides with local measurements of a shared state. [Product-affinity lemma for local measurements](information-between-joined-source-blocks.md#local-measurements-of-a-shared-quantum-state) · [Jain, Shi, Wei and Zhang on bipartite correlation generation](https://arxiv.org/abs/1203.1153)

## Reproduction

Run `python3 -B experiments/check_independent_faces_on_the_neutral_grid.py`. The checker exercises both signs of the particular join, the ordinary face coordinates, torus windings, geometric cuts and rational strength inequalities. It prints the original 24-copy layout and compares a miniature's exact native four-entry conditionals against the product of their exact marginals. At 16 full orientation masses on a miniature with two free selectors and all parents free, 18 conditional tables cover both signs and every subset of the exterior pins. The excess moment against the product of the exact marginals lies strictly between \(9.60\cdot10^{-28}\) and \(9.61\cdot10^{-28}\) throughout. The finite rank-two controls include interference, within-color dependence and a classical mixture. The proposal entry point draws a specified rational mixture of face products followed by an exact full microscopic completion. [Face pairs and proposal](../experiments/independent_faces_on_the_neutral_grid.py) · [Executable controls](../experiments/check_independent_faces_on_the_neutral_grid.py)
