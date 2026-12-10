# Independent sets in binary measurements of the ordinary planar SAT prism

**Theorem.** On the homogeneous even prism, allow both the twin parity and the root parity of one ornamented edge to appear in the received affine observations. Each equation can be unary or binary in the features, involve at most 120 original Boolean names, and use each name at most twice across the system. There are always feasible measurements, a known logical ground energy and an explicitly constructible ground. At the registered temperature, a uniform polynomial-time quantum sampler within total variation \(1/4\) on this family exists if and only if \(\mathrm{NP}\subseteq\mathrm{BQP}\). Under the external premise \(\mathrm P=\mathrm{BQP}\), its existence is equivalent to \(\mathrm P=\mathrm{NP}\). The implication uses a sampler that remains to be constructed. The earlier expected-polynomial classical sampler applies to unary/binary features carried by distinct physical edges. [Distinct-edge positive theorem](binary-feature-measurements-in-the-ordinary-planar-sat-prism.md) · [Original ternary-measurement transfer](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md)

In fact the projection of a uniform conditional ground is the independent-set law of any supplied simple graph \(G\), with probability proportional to \(2^{L|I|}\) for an integer \(L\ge0\). The exact multiplicative constant in the ground count is computable. The case \(L=0\) already suffices for the sampling equivalence.

## One measured edge and its orientation

Use the original twelve-site edge and zero effective field. Let \(y\) be the disagreement of the two twins in the first rooted ornament and \(z\) the parity of the two roots. The entries below are the minimum and the number of attaining assignments of all twelve original logical sites. Orienting the twin at the other end swaps the old endpoint order. [Complete interior enumeration](../experiments/check_long_range_binary_features_on_numbered_prism_factors.py) · [Axiom-free Lean calculation](../lean/MeasuredPlanarOrnamentCodes.lean)

| Old endpoints | \(yz=00\) | \(01\) | \(10\) | \(11\) |
| --- | --- | --- | --- | --- |
| 00 | (−5,2) | (−5,4) | (−4,4) | (−4,4) |
| 01 | (−5,1) | (−5,2) | (−4,2) | (−4,4) |
| 10 | (−5,1) | (−5,2) | (−4,2) | (−3,6) |
| 11 | (−4,5) | (−4,4) | (−3,2) | (−3,4) |

For every choice, the minimum is at least \(-5+ab+y\) at old endpoints \(a,b\). At the oriented state \(10\) there is an extra unit when \(y=z=1\). At \(01\) all four choices attain the lower bound.

Fix one bipartite shore of the old prism in the compiler. For each ordered input edge \(u,v\) of \(G\) allocate three distinct old prism edges. On the first read \(y=x_u,z=x_v\) with the twin oriented at the old vertex of state one. On the second read only \(y=1-x_u\), with the twin at the old vertex of state zero. On the third read only \(z=1-x_v\). These last two complementary features are necessary to the following equal multiplicities. On the chosen shore the three-edge product has the indicated cost above \(-15\) and true count.

| \(x_ux_v\) | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| Chosen shore | (1,12) | (1,12) | (1,12) | (2,18) |
| Opposite shore | (1,4) | (1,4) | (1,12) | (1,12) |

One more edge has \(y=z=1\), imposed by two unary observations and oriented at the zero endpoint of the chosen shore. Here its local excess and count are \((1,4)\) on that shore and \((2,6)\) on the other. To give each occupied vertex activity \(2^L\), allocate \(L\) root-only edges with \(z=x_v\) for each \(v\). Each has one or two minimizing fills according to its bit, at either mixed endpoint orientation. Give each isolated input vertex two additional root features \(x_v,1-x_v\), whose count product is two for both choices. Connect the occurrences of each \(x_v\) in a path, using the indicated signs in the binary parity equations. Distinct features use disjoint logical sites, including the two features of the same ornament. Each logical site is one entire signed thirty-name bundle. A feature occurrence enters at most two path equations, and each fixed feature enters its unary equation once. The original reduction translates all signs to their actual numbered Boolean names. [Compiler and decoder](../experiments/independent_sets_in_binary_measured_planar_sat_prisms.py)

## All feasible selections, including the opposite shore

Write \(h,M\) for the number of old prism sites and edges, \(m=|E(G)|\), \(i_0\) for its isolated vertices, and \(U\) for the spare unmeasured prism edges. The number of occupied twin features is always \(m+1\). For an old word \(X\) the entire energy is bounded below by \(-5M+e(X)-|X|+m+1\). The two bipartite shores are the only minimizers of \(e(X)-|X|\), as proved for the same underlying cubic source. For a feasible feature word with projected set \(S\), the chosen shore costs \(F+e_G(S)\), where \(F=-5M-h/2+m+1\). The opposite shore always costs \(F+1\). Every nonshore old assignment costs at least \(F+1\). Every \(S\), including a conflicting one, is compatible with all observations because each local sector in the table is nonempty. Its optimal energy is exactly \(F+\mathbf 1_{\{e_G(S)>0\}}\). In particular the empty set gives a ground on every input, and determining the unrestricted measured floor takes no independent-set search.

At energy \(F\) the shore is fixed. The disjoint interior fills give the exact ground count
\[
 g=4\,12^m\,2^{i_0}\,3^U
       \sum_{I\text{ independent in }G} 2^{L|I|}.
\]
Each fill has \(2^{29N}\) named exterior lifts at the observed frame, where \(N=h+12M\). There are no additional lane equations. Thus even at \(L=0\) an exact ground count computes the number of independent sets. This is a known \(\#\mathrm P\)-complete enumeration problem. For example, satisfying assignments of a monotone 2-CNF are the complements of independent sets in its clause graph. The transfer here is the exact original-prism identity with its factor and physical lift. [Valiant, *The Complexity of Enumeration and Reliability Problems*](https://doi.org/10.1137/0208032)

## Positive temperature and access

Take \(R=2N+31\) and \(q=w^R\) for the fixed original rational last-cell weight \(w<2^{-7}\). The total conditional nonground probability is at most \(2^Nq\). All lift multiplicities cancel in this bound. Conversely measuring these observations by rejecting unconditioned ordinary words has acceptance at most \(2^Nq^{m+1}\), since the unmeasured prism floor is \(F-m-1\). Access to the unmeasured preparation leaves this conditioning cost outstanding.

Given \(n\) graph vertices, choose \(L=n+5\). Independent sets of size below \(\alpha(G)\) have total relative ground weight at most \(2^n/2^L\le1/32\) compared with one maximum set. Thus a draw within TV \(1/4\) yields a maximum independent set with probability at least \(1-1/32-2^Nq-1/4>2/3\). Decode the designated actual bundle parities, test independence and size on \(G\), and reject an invalid output. False positive decisions are impossible. The graph-to-prism construction, its pin word and its signed observations have polynomial length. An even prism large enough for the worst case can be fixed as a function of \(n\) across all input graphs of that size.

The same lower holds on the \(L=0\) subfamily. Replace each input vertex by \(t=n+6\) mutually nonadjacent copies, and each input edge by all edges between the corresponding copy groups. Choosing a nonempty subset of any occupied group gives exactly \(2^t-1\) possibilities. The occupied groups therefore have the independent-set law at activity \(2^t-1\ge2^{n+5}\) under a uniform independent set of the enlarged graph. Group occupation is directly read from the decoded named witness. This graph enlargement is polynomial. An approximately sampled conditional ordinary word thus decides an NP-complete language. The reverse implication uses the positive integer extension for each signed exterior and Stockmeyer approximate prefix counts, as in the preceding measured-prism proof. Under \(\mathrm{NP}\subseteq\mathrm{BQP}\) the polynomial sequence of approximate counts and sampling coins can be run in BQP with controlled total error. An exact count can also be recovered from the exact weighted partition by scaling out the common ground energy and named factors, since the residual tail in logical units is below \(2^Nq<1/2\). [Previous prefix-counting proof](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md) · [Stockmeyer, *On Approximation Algorithms for #P*](https://doi.org/10.1137/0214060)

## Original numbered inputs

On every four-vertex simple graph, every projected set, and \(L=0,1,2\), the signed paths were solved from their equations and both original shore costs and all multiplicities checked. These 3,072 cases include isolated vertices, empty graphs and positive conflict counts. On the actual side-six prism, the four-vertex star and four-vertex path each have three input edges, use the same 18 physical edge slots, old pins and 389,310 registered pivots, and have the same measured floor \(-92\). At \(L=2\) the star has 891,648 logical grounds and the path 449,280. Their projected weights by size are respectively \((1,16,48,64)\) and \((1,16,48)\) after dividing by 6,912. Each rank-18 measurement system used at most 120 names in a row and at most two rows per name. All sixteen feature sectors were acquired from the physical inputs and priced by exhaustive old words. A separate width-four sum-product on the same original edge factors checked every sector histogram, the full logical support and all 510 occupied energy levels. The earlier measured join agreed directly at rank four on a single-arc control in the identical printed file. The disjoint-edge positive sampler detected the overlapping features. [Original phase and width-four replay](../experiments/check_independent_set_laws_on_jointly_measured_sat_prisms.py) · [All four-vertex wirings](../experiments/check_joint_feature_prices_on_every_four_vertex_graph.py)

Eight genuine finite-temperature samples were taken at each recorded input and the largest decoded set was retained. The original rank-zero native repair used the same signed observations. Every sample met all observations, and every completed word in the following table was checked on the unrolled verifier. The cutoff was 1,094,934.375.

| Actual layout | Graph | Selected set | Selected native loss | Native repair decoded set | Repair loss |
| --- | --- | --- | ---: | --- | ---: |
| Ordinary | Star | \(\{1,2,3\}\) | 1,116,233 | \(\{0,1,2\}\) | 1,977 |
| Ordinary | Path | \(\{0,2\}\) | 1,056,819 | \(\{1,2\}\) | 1,977 |
| Decorated | Star | \(\{1,2,3\}\) | 1,056,298 | \(\varnothing\) | 1,943 |
| Decorated | Path | \(\{0,3\}\) | 1,034,383 | \(\{0\}\) | 1,943 |

Each ordinary completed map was evaluated on 221,906,700 original clauses and each decorated map on 291,982,500. The finite sampler explicitly enumerated component choices and original endpoint assignments. Its cost grows exponentially in general. Efficient sampling of the general measured law remains open. Family 947.
