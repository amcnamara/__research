# One optimal Gram on all the contacts of a cubic NAE source

Let a connected bridgeless loopless cubic graph \(G\) have \(k\) vertices, allowing parallel edges. Put one 21-row signed NAE block at each vertex. Its three cores are the three incident edge variables, shared at both endpoints. The other 21 variables of each block are private. One may independently negate each source variable throughout, reverse any whole NAE row, and permute labels, rows and their slots. There are \(21k\) native rows and \(42k\) ordinary clauses. Write \(F\) for the actual number of native failures, which equals the number of failed ordinary clauses.

There is a polynomially constructible optimal Gram for which a **single isotropic Gaussian hyperplane** satisfies
\[
                \Pr(F<r)\ \ge\ \tfrac15\sqrt{r/k},\qquad 0<r\le k .       \tag{1}
\]
In particular a perfect word has probability at least \(1/(5\sqrt{k})\). The registered passing threshold \(21\gamma k\) has a constant success probability at fixed \(\gamma>0\). A deterministic direction in the same Gram gives a perfect word. These search guarantees coexist with exponential full physical importance cost even when an arbitrary shared-core choice followed by fair private bits is available as a fallback.

A common three-vector equilateral palette exists exactly when \(G\) has a proper three-edge-coloring. Every bipartite cubic contact graph admits that palette. The Petersen graph does not, but (1) still applies. An infinite connected family assembled from Petersen blocks has no three-edge-coloring and has a uniform positive probability of perfect isotropic rounding. [21-row signed block](when-the-global-nae-gram-selects-an-odd-cycle.md) · [Earlier one-contact chain and tie-break](direct-hyperplane-rounding-on-the-odd-cycle-chain.md)

## Matching vectors and the printed source

In unswitched coordinates a block has equilateral cores \(i,j,l\), three primary rows \((i,j,z_{ij})\), and three copies of each helper type \((i,-z_{ij},w)\) for each incident endpoint \(i\). Each \(w\) is a distinct private site. On unit Gram vectors, the local signed correlation sum obeys the exact identity
\[
       S_v+27=\tfrac12\|i+j+l\|^2+
               \tfrac13\sum_{\text{helpers}}\|i-z_{ij}+\tfrac32w\|^2 .
\]
Summing counts the correct objective with all shared cores. A palette of just three fixed equilateral vectors requires the three incident variables to have three different vectors at every vertex. This gives a proper edge-coloring, and any such coloring supplies a palette. In a bipartite cubic graph a perfect matching exists by Hall's condition, and the remaining even cycles alternate in two further colors.

For an arbitrary bridgeless cubic graph, set \(x_e=1/3\). The vertex sums are one. Every nontrivial odd vertex set has an odd cut in a cubic graph and the cut cannot have size one. Its \(x\)-weight is at least one. The perfect-matching polytope theorem therefore supplies a probability distribution \(p_M\) on perfect matchings with \(\Pr(e\in M)=1/3\) for every edge. A rational distribution with polynomial support and polynomial bit length can be found in polynomial time. The construction allows the support to grow with \(k\). [Edmonds, matching polytope](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf) · [Mömke and Svensson, Lemma 2.2](https://arxiv.org/abs/1104.3090) · [Vazirani, constructive decomposition](https://arxiv.org/abs/2010.05984)

Use \(L^2(p)\) for the real coordinate space and put \(c_e(M)=(3\mathbf1[e\in M]-1)/\sqrt2\). Each \(c_e\) has norm one. At every cubic vertex the three functions sum identically to zero, so each of their pairwise inner products is \(-1/2\). Introduce **one** vector \(q\) perpendicular to the entire core space, of squared norm \(15/16\). For the pair \(i,j\) with third core \(l\), set
\[
                     z_{ij}=l/4+q,\qquad w=-2(i-z_{ij})/3 .
\]
These vectors have unit norm since \(\langle i,z_{ij}\rangle=-1/8\). All the displayed squares vanish. Thus the signed optimum is \(-27k\), the construction attains it, and every optimum makes each helper identity hold. The Gram is rational using the rational matching weights. Multiply the vectors by the corresponding signs to undo the source switches.

If only the signed rows are given, raw degrees 16, 7 and 1 distinguish cores, primaries' private \(z\)'s and helpers. Compare the two relative signs in each primary to its all-positive template and in each helper to \((+,-,+)\) with the roles identified by degree. Propagation on this connected incidence structure recovers the site switches up to a global reversal, even with arbitrary whole-row reversal. Each primary supplies a pair of core sites, retaining multiplicities. A core has four neighboring incidences. At one core try the at most three splits into two unordered pairs that could complete its two incident stars. Knowing a star at any reached core determines the opposite star from its remaining two incidences. Propagate and reject conflicts. Check the resulting triple multiset against the original pair multiset, verify each core has two star endpoints, and retain a bridgeless connected root. At least the generative root survives. Repeated stars and parallel edges can be checked by multiplicity. Assign each primary's private \(z\) to a corresponding star occurrence of its two core sites. Its helpers already name both their core and their \(z\). Every step is polynomial. The checker recovers the stars on shuffled signed rows, including \(K_4\), where triples in the line graph can also come from graph triangles.

Independent occurrence changes need a separate condition. If the sign of the same shared core is switched inside just one of its two blocks on \(K_{3,3}\), subtracting the three right core-sum equations from the three left ones leaves twice one unit core. Cauchy–Schwarz gives \(\sum_v\|\sum_{e\ni v}c_{ve}\|^2\ge4/6\) for those signed local cores. The optimum exceeds the local lower bound by at least \(1/3\), although every Boolean core word still admits a private extension. This records the boundary of the consistent site-switch assumption.

## Actual loss of the common hyperplane

Write \(Y_e=\langle c_e,H\rangle\) for the common core Gaussian and let \(t\) be its independent standard normal coordinate in the \(q\) direction. The primary's private projection is \((Y_l+\sqrt{15}\,t)/4\). All helpers pass almost surely by their positive linear dependence in signed literal coordinates. At each vertex the three core projections sum to zero. The one of greatest absolute value is the unique sign, opposite the other two. Let \(L_v\) be this signed projection. The only possible failed primary joins the other two cores. Its actual indicator is
\[
        \mathbf1\{tL_v<0,\ |L_v|<\sqrt{15}|t|\}.                         \tag{2}
\]
All claims about a generic direction disregard the null set of projection ties.

Inside each core plane the local Gaussian is isotropic in two dimensions. Write it in polar coordinates with radius \(R_v\), and fold the angle to \(\theta\in[0,\pi/6]\) around the nearest of the six signed core directions. Then \(|L_v|=R_v\cos\theta\). The sign of \(L_v\) is fair independently of its absolute value, the angle is uniform on that interval, and \(\Pr(R_v\le x)=1-e^{-x^2/2}\). By (2) the conditional probability of a failure at any one vertex is
\[
 p(t)=\frac3\pi\int_0^{\pi/6}
           [1-e^{-15t^2/(2\cos^2\theta)}]\,d\theta
        \ \le\ \tfrac12(1-e^{-10t^2})\ \le\ 5t^2.                       \tag{3}
\]
Integrating over \(t\) gives the unconditional mean \(k\mu\) with \(\mu=1/2-(3/\pi)\arcsin(1/8)\). For example the integral of the surviving exponential reduces to \(\int_0^{\pi/6}\cos\theta/\sqrt{15+\cos^2\theta}\,d\theta=\arcsin(1/8)\). This agrees with the local two-vector sign identity on the entire optimal face.

Conditionally on \(t\), Markov's inequality gives \(\Pr(F\ge r\mid t)\le5kt^2/r\), irrespective of correlations between blocks. Put \(b=\sqrt{r/(5k)}\) and let \(\phi\) be the standard normal density. Integrating only over \([-b,b]\) gives
\[
 \Pr(F<r)\ \ge\ 2\int_0^b(1-t^2/b^2)\phi(t)\,dt
       \ \ge\ \frac{4e^{-1/10}}{3\sqrt{10\pi}}\sqrt{r/k}
       \ >\ \tfrac15\sqrt{r/k}.
\]
This proves (1). For \(21\gamma>1\) the entire support has \(F\le k<21\gamma k\). The isotropic law is stated in the usual Gaussian model. A polynomial-bit approximation preserves the inverse-polynomial probabilities: truncate the polynomially many independent normals at magnitude \(k+O(1)\), approximate their one-dimensional grid masses to inverse-polynomial total error, and couple each coordinate to mesh \((k+1)^{-5}\). The induced Euclidean perturbation is at most the mesh times the square root of the support dimension, which can be at most \(3k/2+2\) by affine dependence elimination. Each of the \(45k/2\) unit site projections has standard Gaussian density bounded by one, so the chance of a changed sign is \(o(k^{-1/2})\) after choosing the grid mass error smaller than this. The univariate masses on this grid can be integrated to the required precision in polynomial time by Taylor expansion of the exponential on the bounded interval. The matching weights and their square roots can be evaluated to the same precision.

There are also deterministic readouts. In the coordinate of any supported matching the three local core values are proportional to \(2,-1,-1\). The projected \(z\) has one quarter of its opposite core's value, and all helper projections are nonzero. The result is a perfect word. Equivalently the line of \(q\) is recovered from a signed primary by taking \(4z_{ij}+i+j=4q\) in template coordinates. Every generic normal perpendicular to that line gives a perfect word. This latter choice changes the readout distribution.

## The bipartite and Petersen controls

With a proper three-edge-coloring the three equally weighted matching colors give one common triangle. All blocks then fail simultaneously by (2). The probability of a perfect word is exactly \(1-\mu\), or about 0.619679. The Petersen graph has six perfect matchings. Every edge belongs to two and each pair of matchings intersects in exactly one edge, verified by enumerating the finite graph. A three-edge-coloring would give disjoint perfect matchings. Its absence rules out the common triangle. The six equally weighted matchings still supply the optimal Gram above. In 32,768 seeded Gaussian draws, 5,436 were perfect on Petersen and 20,376 on \(K_{3,3}\). These counts are observations. The proved Petersen probability is at least \(1/(5\sqrt{10})\).

For a growing example remove the same edge \(uv\) from each of \(m\ge2\) Petersen copies and restore degree three by joining \(u_j\) to \(v_{j+1}\) cyclically. Each deleted copy remains connected. Original cycles using \(uv\) can route through the other copies, and the new edges lie on a cycle. The graph is therefore connected and bridgeless. In a putative coloring, each color is a perfect matching. Its number of edges leaving any ten-vertex copy must be even, so the only two outgoing edges have the same color. Reinstating \(uv\) in that color would color Petersen, a contradiction. Lift each of its six matchings, using every new join precisely when the deleted edge was in the matching. Every local triple of vectors is then the same as its Petersen counterpart. For the same hyperplane the actual loss on \(10m\) blocks is exactly \(mF_{\rm Petersen}\). Hence this growing non-three-edge-colorable family has the same positive perfect probability as the base.

## Full physical importance cost

Let \(\pi\) be the full positive compiler law at any original fixed strengths and legal layout. A tie-free hyperplane on **any** optimal Gram satisfies every helper by the local identity. The pure rounded law has zero support on a positive physical event. Even allow up to \(T\) adaptive attempts, each either a tie-free optimal-Gram readout or a fallback that chooses the entire shared-core word arbitrarily before drawing fresh independent fair bits at all private sites. The returned word may be selected using the observed trials and physically completed in any way. For sufficiently large \(k\),
\[
 C(\pi,Q_{\rm full})\ \ge\
  \bigl(1-0.55^N-e^{-\eta_a^3 k/4}\bigr)^2\,3^k/T,\quad
 \eta_a=[1+(342/341)^{129a}]^{-1},\quad
 N=\lceil\sqrt{129k/2}\rceil^2 .                                       \tag{4}
\]

To see the physical event, select at least \(k/4\) pairwise nonadjacent graph vertices greedily and take one helper row from each. These three-site rows are disjoint. A single raw bit meets at most 16 native rows. Its pin and the two guarded ORs per row can change at most \(a(1+16\cdot2\cdot4)=129a\) physical letters at fixed hidden spins. Each changes weight by at most \(342/341\) in either direction, so each prescribed bit value has conditional probability at least \(\eta_a\), including after arbitrary marginalization of other coordinates. Expose the three bits of a chosen failing word on successive disjoint rows. The probability of seeing no failed helper is at most \((1-\eta_a^3)^{k/4}\). The original YES bound gives \(\pi(F\ge21\gamma k)\le0.55^N\). The joint event of a helper failure and \(F<21\gamma k\) therefore has at least the mass inside the parentheses of (4). [Physical passing mass at original constants](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

On a fair-private trial condition on every core. For one pair of equal cores the private loss generator is \(A=(z+b^6)/2\) with \(b=(1+z)/2\). Either the private primary bit matches the pair, costing one primary and no helpers, or it differs and six helpers can fail independently. For unequal cores the generator is \(B=b^3\). All these private groups are independent given the cores. Each block has either three equal pairs or one equal and two unequal pairs. At \(z=1/3\), \(A=307/1458<B=8/27\) and the largest block generator is \(AB^2=9824/531441\). The exact inequality \(3^{29}(AB^2)^8<1\) gives
\[
 \Pr_{\rm fallback}(F<21\gamma k\mid\text{all cores})
 \ \le\ [3^{21/8}AB^2]^k<3^{-k},
\]
using \(\gamma\le1/8\). No generic optimal-Gram draw can enter the joint event. A union bound prices the attempts and Cauchy–Schwarz on that event proves (4). The private fair-bit assumption pertains to fresh fallback values. Deliberate changes to rounded helpers or sampling their physical conditional constitute different source proposals.

The checker verifies the signed Gram optimum, tie-free coordinate witnesses, and printed graph recovery on shuffled \(K_{3,3}\), Petersen, \(K_4\), and the triple-edge cubic multigraph. It also checks an unequal rational matching distribution on \(K_{3,3}\), direct literal losses for 200 normals on each graph, 768 common-normal comparisons on growing Petersen joins and 512 exact private edge fillings. [Reproducer](../experiments/hyperplanes_on_cubic_nae_contacts.py)

    python3 -B experiments/hyperplanes_on_cubic_nae_contacts.py
