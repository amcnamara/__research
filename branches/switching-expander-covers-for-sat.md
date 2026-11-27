# Choosing switches that split an expanding graph

There is a deterministic polynomial reduction from SAT to the following graph promise. The input specifies local binary switches in an undirected regular multigraph on \(2N\) vertices with a fixed-point-free involution. Every setting is a two-sheeted cover of a connected, uniformly expanding base graph (its loops may depend on the setting). On YES, some setting gives two disjoint expanding components exchanged by the involution. On NO, **every setting gives one expander**, with a uniform positive normalized spectral gap. The maximum degree and the number of ports controlled by each bit are constants. At a setting with a sufficiently small eigenvalue on the antisymmetric subspace, a polynomial algorithm recovers an original word below the source's raw NO threshold.

## An exact gate on the annotated source

Use the [bounded-occurrence high-girth signed Not-2 image](high-girth-near-parity-moments.md) with fixed sufficiently small \(0<\alpha<1/40\). There are \(M\) blocks. Their first spin is a signed left variable \(F\); \(G,H\) are signed spins of distinct right sites \(j,k\). A true literal has sign \(-1\). The block forbids the three patterns of weight two. Write \(v\) for the fraction of its \(3M\) native clauses violated, \(e=\mathbb E(1+FGH)/2\) for the block parity error, and
\[
                   u=\tfrac14\mathbb E(1-F)(1-GH).
\]
In \(u\) a block is active exactly when its left literal is true, and fails exactly when its signed right spins disagree. All three spins come from the *same* word throughout. Every satisfying word has \(u=0\), including at parity exceptions.

The source guarantees \(|v-e/4|\le\alpha\) on every word, using sufficiently tight upstream parameters. It also has \(v\ge1/8-\alpha\) on NO. Set \(L=F+G+H+FG+FH+GH\). The source identity \(v-e/4=-\mathbb E L/24\) gives \(|\mathbb E L|\le24\alpha\). Flip all the right sites and average the two expressions for \(L\). The surviving terms give \(|\mathbb E(F+GH)|\le24\alpha\). Expanding the gate gives
\[
             |u-e/2|\le6\alpha,\qquad |v-u/2|\le4\alpha.
\]
Thus \(u\ge h=1/4-10\alpha>0\) on every NO word. Conversely **any** word with \(u<h\) already has \(v<1/8-\alpha\). This transfer explains why a zero-error gated graph is available on the very same input whose full preferred parities need corrections. The gate is Håstad's OXR predicate up to literal signs. Perfect-completeness hardness for OXR is established; the all-word comparison here keeps the original Not-2 loss and allows the left variables to serve as separate switches. [Håstad, JACM 2001, §6](https://people.kth.se/~johanh/optimalinap.pdf) · [Source transfer](prescribed-exceptions-in-near-parity-sat.md)

## The two sheets and the fixed degree

Let \(n\) be the number of used right sites and \(D\) the constant maximum number of occurrences per site on either side. Add dummy right vertices to reach \(N=\lceil\sqrt n\rceil^2\le4n\le8M\). On the \(N\) vertices install the degree-eight Margulis–Gabber–Galil multigraph on the square, retaining its directed ports with their paired reversals. Its unsigned normalized Laplacian gap is at least \(g_0=1-5\sqrt2/8>0\). A self-inverse loop port can be left permanently positive; every other undirected scaffold edge has its own free binary sign. These choices suffice to realize products \(y_jy_k\) for any right vertex signs, also on loops. The [expander and walk convention](high-girth-near-parity-gap.md#bounded-occurrence-without-sacrificing-perfect-completeness) is the same used for the bounded-occurrence source. [Eight-port spectral bound, Theorem 8.2](https://www.math.ias.edu/~avi/BOOKS/expanderbookr1.pdf) · [Gabber and Galil, JCSS 1981](https://doi.org/10.1016/0022-0000(81)90040-4)

At each real vertex allocate another \(D\) ports, one per incident block, and fill unused ports by positive holds. A block on \(j,k\) uses its left variable as switch. On activation connect its two ports with sign \(\sigma\), the product of the two right literal signs. On deactivation each endpoint holds with sign \(+1\). All dummy block ports hold. Set \(d=D+8\). The signed symmetric transition operator \(P_s\) adds each neighbor's value multiplied by the port sign and averages over the \(d\) ports. The unsigned operator \(P\) omits that factor. The actual cover acts on vertices \((j,t)\), \(t\in\{\pm1\}\), and a sign \(\sigma\) sends \(t\) to \(\sigma t\). This description also defines the cover when a base port is a loop. Each native switch controls at most \(D\) block edges; on the linear block image the edges of one color have disjoint right endpoints. No selector changes the degree. The base has Poincaré gap \(g=8g_0/d\) or greater by adding nonnegative edge energies to the scaffold.

On YES take the left signs of a satisfying word and set every free scaffold sign to the corresponding product of right vertex signs, arbitrarily extending the word to the dummy vertices. All active edges and holds agree with that gauge. The cover decomposes into its two copies of the expanding base.

## A gap that also gives a decoder

For any fixed switches the symmetric and antisymmetric subspaces of the cover carry \(P\) and \(P_s\), respectively. All norms below use the uniform measure on base vertices. For a real unit vector \(f\), put \(\varepsilon=\langle f,(I-P_s)f\rangle\), let \(y=\operatorname{sign} f\) with arbitrary ties, and let \(p\) be the mass of signed port transitions violated by \(y\). The following bound includes the zeros of \(f\):
\[
                         \varepsilon\ \ge\ pg/5 .
\]
Indeed the unsigned energy of \(|f|\) is at most \(\varepsilon\) by the reverse triangle inequality. Put \(\mu=\mathbb E|f|\). The unsigned gap gives \(1-\mu^2\le\varepsilon/g\). On a wrong port the magnitude of the signed difference of \(f\) equals \(|f(j)|+|f(k)|\). The triangle inequality in edge \(L^2\), using the stationary vertex marginal at both ends, gives
\[
          2\mu\sqrt p\le \sqrt{2\varepsilon}+2\sqrt{\varepsilon/g}.
\]
Rearranging gives \(\varepsilon\ge4pg/[(2+\sqrt{2g})^2+4p]\ge pg/5\) because \(p\le1,\ g\le2\). This is the scalar signed synchronization estimate in a form using the decoded **specific** sign word. [Graph connection Laplacian](https://arxiv.org/abs/1204.3873)

Every failed active native block contributes two wrong ports, hence \(p\ge 2uM/(dN)\ge u/(4d)\). Define \(c=hg/(20d)\). On NO every antisymmetric Rayleigh quotient is at least \(c\). The full graph therefore has normalized Laplacian gap at least \(c\), since the symmetric sector has gap at least \(g\). This excludes any additional component. On any input a vector of quotient strictly below \(c\) yields \(u<h\) and a low-loss raw word by taking its signs and the known left switches. Fixed positive numerical slack permits ordinary polynomial-precision eigensolving. Even on intermediate settings the sign word can be checked directly. Adding one-half laziness changes the Laplacian threshold to \(c/2\) and bounds all transition eigenvalues below by zero.

This is an exact characterization of the outstanding search in a bounded-degree family. A uniform BQP algorithm distinguishing a switchable split from uniform expansion on every output of this reduction gives SAT in BQP, hence \(P=NP\) under the external premise \(P=BQP\). For any *supplied* setting the two spectral tests are classical polynomial-time operations. The remaining task is the choice of the switches or a decision obtained without finding them. [Finite controls](../experiments/switching_expander_covers_for_sat.py)
