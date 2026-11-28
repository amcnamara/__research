# Retuning one cluster sweep on two joined expanders

Take the two joined Margulis equality expanders on \(n=2L^2\) source vertices, with \(8\mid L\), and use the original fixed compiler strengths. The physical target is \(\pi\), the homogeneous active disagreement odds satisfy \(0<t=2\lambda/(1+\lambda^2)\le2^{-95}\), and the passive source product has one-bit odds \(\lambda\). From either globally aligned spin word a proposal independently closes each bond with a common probability \(\sigma\in[0,1]\) and gives each remaining component a fair spin. It may choose \(\sigma\) after reading the clauses, use an arbitrary distribution over such choices, mix with the exact passive product, and complete the other physical variables arbitrarily. For every sufficiently large member of the family,
\[
       C(\pi,Q_{\rm full})\ge \tfrac14\exp(\kappa(t)n)
       \quad\text{for a fixed }\kappa(t)>0 .
\]
The same source event separates all tunings. It counts isolated single defects and aligned adjacent pairs in specified finite neighborhoods. The rate below can be very small at the compiler temperature. [Original-strength construction](sampler-counterexamples.md#one-color-sweep-misses-opposite-phases-in-two-connected-regions) · [Ordinary one-sweep bound](interior-defects-after-a-joined-cluster-sweep.md)

## The local graphs in the printed family

In each \(L\)-square torus write \(H_j(x,y)=(x+2y+j,y)\), \(V_j(x,y)=(x,y+2x+j)\) for \(j=0,1\). The four forward maps and their inverses specify the eight incidences with multiplicity. For all but \(O(L)\) choices of \(u\) in a torus, the horizontal edge \(uv\), \(v=H_0u\), has the following properties before applying the matching. Both endpoints have eight distinct neighbors. The open neighborhood of \(u\) is independent, and the two endpoints have no common neighbor. Among the fourteen remaining neighbors there are two vertex-disjoint edges, from \(H_1u\) to \(H_1v\) and from \(H_1^{-1}u\) to \(H_1^{-1}v\), since the horizontal shears commute.

Here is a uniform count of exceptions, including composite \(L\). Consider the fixed finite list of affine maps on \(\mathbb Z^2\) represented by words of length at most three in these generators. Two distinct maps have the same value at only \(O(L)\) torus points for sufficiently large \(L\). A nonconstant difference in one coordinate imposes \(a x+b y=c\bmod L\) with a fixed nonzero coefficient, which has at most \(O(L)\) solutions. A nonzero constant difference never vanishes for large \(L\). The eight neighbor maps are distinct, and none fixes every point. A length-three word cannot be the identity because modulo four its linear part is \(I+2(hE_{12}+v'E_{21})\) with \(h+v'=3\), counting horizontal and vertical factors irrespective of their signs. Thus a triangle can occur only at an exceptional point. This also excludes a common neighbor on \(uv\). For the two commuting squares the four indicated boundary \(x\)-coordinate offsets from \(u\) are \(2y+1,4y+1,-2y-1,-1\). They are pairwise distinct affine expressions and avoid the two centers generically. Removing starts for which \(u\) or \(v\) meets the inter-region matching costs at most \(2L^2/64\) per torus since \(H_0\) is a permutation. Across both regions at least \(n/2\) horizontal starts satisfy all requirements for large \(L\).

For a singleton patch take \(u\) and its eight neighbors. For a pair patch take \(u,v\) and their fourteen external neighbors. In either patch prescribe zero on these neighbors and one on every vertex just outside the patch adjacent to it. All edges leaving the patch then disagree irrespective of the center orientation tested. Possible matching edges at boundary vertices are included. The pair test compares \(11\) with \(00\) conditional on alignment of the pair.

## Conditional odds under the common tuning

Put \(z=\sigma/(2-\sigma)\). For a prescribed source word the sweep probability is \(\sigma^{E(x)}F_\sigma(G_x)\), where \(E(x)\) counts disagreements, \(G_x\) contains its agreeing edges, and \(F_\sigma(H)=\mathbb E\,2^{-K}\) under independent bond retention \(1-\sigma\) on \(H\). Here \(K\) counts surviving components, including isolated vertices. The prescribed exterior disconnects the agreeing graph across the patch boundary. Its external factor therefore cancels from the odds, for every assignment farther outside. When \(\sigma=0\) the proposal only outputs globally monochromatic words.

For a graph of order \(N\), size \(e\), and retained set \(A\), write \(\ell(A)=|A|-N+K(A)\) for its cycle rank. The per-edge expansion \(2^{-K(A)}=2^{-N}2^{|A|-\ell(A)}\) gives
\[
 F_\sigma(H)=2^{-N}(2-\sigma)^e\,
                \mathbb E_{\,1-z}\,2^{-\ell(A)} .
\]
The subscript gives the new independent retention probability. For the isolated star the all-zero graph is a tree and flipping its center deletes all eight bonds, so the exact defect odds are \(z^8\).

For the isolated pair let \(G\) be the all-zero patch and \(G'\) the graph after flipping both centers. The latter removes fourteen edges and retains \(uv\). The pair odds are
\[
 O(z)=z^{14}\frac{\mathbb E_{1-z}2^{-\ell(G'_A)}}
                       {\mathbb E_{1-z}2^{-\ell(G_A)}}\ge z^{14}.
\]
The inequality holds by using the same bonds in both graphs. The full \(G\) is connected, and \(G'\) consists of the central pair and the components on fourteen boundary vertices. The two disjoint boundary edges leave at most twelve such components, hence \(\ell(G)-\ell(G')\ge2\). There are at most 64 edges in \(G\) because it lies inside one degree-eight torus and has sixteen vertices. Under retention \(1-z\) the probability of missing any edge is at most \(64z\). Bounding the numerator below by \(2^{-\ell(G')}\) and the denominator above by \(2^{-\ell(G)}+64z\) gives
\[
                     O(z)\ge\frac{4z^{14}}{1+2^{-24}}
                     \qquad (0<z\le2t).
\]
This keeps the multiplicity and connectivity of the actual patch.

## The physical comparison at the same exterior

Let \(P\) be the physical source law conditional on the active selector majority, which has probability at least \(31/32\). The odds of flipping the isolated star center from zero to one lie between \(t^8/g_1\) and \(g_1t^8\), with \(g_1<7/5\). The odds of \(11\) versus \(00\) on the isolated pair lie between \(t^{14}/g_2\) and \(g_2t^{14}\), with \(g_2<11/6\).

For the singleton, its source pin and sixteen incident clause selectors must be active to use the homogeneous odds \(t^8\). At fixed complete source word each exception has probability at most \(1/396\) under the majority conditioning. The changing private controls are at most \(81a\), where \(a\) is the private-edge repetition count. For the pair, keep both pins and the thirty clauses on the fifteen distinct incident edges active. The central equality stays satisfied at either orientation. At most \(152a\) private controls can vary while summing the incident gates. With \(D_0\ge6a\) and \(\rho^{D_0}\le1.01\), the local bridge comparison and the good-selector probabilities at both words give
\[
 g_1\le1.01^{27}(396/379)<7/5,\qquad
 g_2\le1.01^{51}(396/364)<11/6 .
\]
All estimates are uniform over the remaining source words and the physical ring order. [Fixed-word selector and bridge argument](interior-defects-after-a-joined-cluster-sweep.md#a-physical-conditional-odds-estimate)

Use the following two tests. In a singleton record the physical defect probability is at least \(7t^8/10\). If \(z^8\le(2/3)t^8\), its sweep probability is at most \(2t^8/3\). In a pair record the physical conditional probability of \(11\) given alignment is at most \(11t^{14}/6\). If \(z^8>(2/3)t^8\), the sweep probability is at least \(19t^{14}/10\). For \(z>2t\) use \(O(z)\ge z^{14}\). For \(z\le2t\) use \(4(2/3)^{7/4}/(1+2^{-24})>39/20\) and convert odds to probabilities at \(t\le2^{-95}\). The passive product has aligned-pair probability \(\lambda^2/(1+\lambda^2)\ge19t^{14}/10\) since \(t\le2\lambda\) and \(\lambda\le2^{-96}\).

## Correcting the odds on a fixed collection of patches

There is an evaluable correction to the two local odds on any fixed disjoint packing. Set \(\sigma=2t/(1+t)\), so \(z=t\), and reweight the independent bond draw inside each designated pair patch by \(2^{\ell(A_{\rm patch})}\). Each of these bounded tables normalizes separately and can be sampled exactly at rational \(t\) in linear total work over the patches. Conditional on a tested spin word with its prescribed shell, all bonds connecting that patch to the rest must be closed. Its contribution \(2^{-\ell(A_{\rm patch})}\) in the expansion then cancels against the reweighting. The aligned-pair odds become the active value \(t^{14}\) for \(11\) versus \(00\); the tree star already has odds \(t^8\). This verifies the two active conditional probabilities whenever the corresponding shell occurs. Reweighting the cycle rank on the entire bond graph gives the full active spin law by the same expansion, but the bond draw then requires its joint normalizer or an independent sampling algorithm.

## A common event with exponentially small proposal mass

All prescribed spins lie within graph distance three of the horizontal start. Greedily choose starts at distance at least seven, removing at most \(B=1+9\sum_{j=0}^5 8^j\) candidates per choice. Divide the retained starts into two groups of sizes \(M_A,M_B\ge n/(8B)\) for large \(n\), using the first for singleton patches and the second for pairs. The complete patches and their prescribed exteriors are disjoint.

A singleton is eligible when its prescribed exterior occurs. A pair is eligible when its prescribed exterior occurs and it is aligned. In the latter group the record exposes the alignment flag while hiding the common value. Any specified local pattern on at most 160 vertices has conditional probability at least \(\beta=(t^9/3)^{160}\) under \(P\) given arbitrary spins outside that set. Indeed the one-site physical odds estimate on arbitrary neighborhoods gives either spin probability at least \(t^9/3\). Prescribing the zero centers and the specified exterior uses at most 160 vertices in each patch. Thus the eligible count in each group stochastically dominates \(\operatorname{Bin}(M_i,\beta)\), by successively revealing the disjoint patches. Both counts are at least \(\beta M_i/2\) except on a \(P\)-event of probability at most \(2e^{-\beta n/(64B)}\).

Require these two count thresholds and require the fraction of singleton defects to be at least \(11t^8/16\) and the fraction of \(11\) orientations among eligible pairs to be at most \(15t^{14}/8\). This defines one event \(D\) on the source word. In either group fix the exterior of every center or center pair. For the pairs also expose alignment, and reveal the values of ineligible pairs. The conditional odds bounds above apply at every complete choice of the other hidden orientations. Averaging therefore preserves the corresponding probability bounds at each prefix. In both groups the physical mean is on the accepting side by at least \(t^{14}/80\). Under each fixed tuning at least one group is on the rejecting side by that margin. The pair group rejects the passive component by the same argument. Conditional Hoeffding bounds for the successive indicators, with
\[
 \kappa(t)=\frac{\beta t^{28}}{51200B},
\]
give \(P(D)\ge1-2e^{-\beta n/(64B)}-2e^{-\kappa(t)n}\) and \(Q_X(D)\le e^{-\kappa(t)n}\). At \(\sigma=0\) no prescribed shell occurs. The proposal bound is uniform under any mixing of the components. For large \(n\), \(\pi_X(D)\ge(31/32)P(D)\ge1/2\). The full second-moment bound follows from Cauchy–Schwarz on \(D\).

The checker finds 17,584 eligible horizontal starts on five torus sizes, including 13,936 at side 128. On an actual 17-edge patch it enumerates all bond subsets. Its two four-cycles share the central edge and their outer cycle has length six. With \(p=1-z\) the exact pair odds are \(z^{14}/(1-p^4-p^6/2+3p^7/4)\). The program checks this formula and the cycle-rank correction at seven tunings, the four homogeneous padded-gate weights and the rational margins in both regimes. [Reproducer](../experiments/retuned_joined_cluster_bonds.py)
