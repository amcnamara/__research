# Reading a coloring without any pad or block names

December 14, 2026. Take the original graph reduction of [the deterministic norm construction](deterministic-common-zeros-with-polynomial-check-support.md) at `e643e2e68` with its fixed public exponent $c$. Give the reader just two homogeneous check matrices and a proposed pair of physical words. The matrices may be in arbitrary row bases. Apply one unknown permutation to the physical coordinates and arbitrary independent column signs at the two primes. A covering pair means that both words satisfy the respective checks and no coordinate is zero in both.

**Every covering pair gives a verified three-coloring of a recovered copy of the original graph in deterministic polynomial time.** The graph and edge correspondence are determined by the matrices alone. The pair is used to supply colors. No pad positions, block partition, scale factors, old check equations, graph or vertex labels are arguments of this procedure.

The [earlier acquisition](from-two-sets-of-physical-positions-to-a-coloring-and-back.md) removed global evaluation terms by shortening on positions from specified old-zero pads. There are no such evaluation terms or pads here. The [reserve corrections](deterministic-common-zeros-with-polynomial-check-support.md#exact-rate-and-projection) can have large dimension. We avoid any enumeration of their values. The claim is on the generated graph family. Independently verifying that arbitrary matrices are generated, finding a cover or producing the signed physical lift of a coloring are separate tasks.

## Short differences on systematic rows

Recover the number $d$ of graph edges from the length $`N=dB`$. The public block length $`B=(Q^2-Q)/2`$ is nondecreasing in $d$, so the product is strictly increasing. Let $V$ be one received kernel. It consists of an old edge-difference vector repeated on blocks, plus independent private terms $`L_e`$ from the norm table and zero-sum reserve at each edge $e$. Use the true coordinates only in this proof.

If an old symbol is nonzero, then every representative in its block has weight at least

```math
 B/2-(B/100+1)\ge 0.48B.
```

Indeed a private table row combination is zero everywhere or takes any specified value on fewer than half the positions by the [one-prime character bound](deterministic-common-zeros-with-polynomial-check-support.md#extension-field-counts-the-holes). Only the reserve can change the conclusion, at the displayed cost. A nonzero graph difference activates at least eleven edges. If the twelve-clique has two vertex values, at least eleven edges differ there. Otherwise an outside vertex differs from all twelve. Thus **every word of weight at most $B$ is private**. A general private word can have much larger weight.

Choose any systematic basis of $V$ with information set $I$. Write $`I_e`$ for the hidden subset of information positions at edge $e$ and $`\ell_e=\dim L_e`$. The private restriction to $`I_e`$ is injective by the information property and the ability to insert it alone. The whole restriction has rank $`\lvert I_e\rvert`$ by independence and can add at most one rank. Therefore

```math
 \lvert I_e\rvert \in \{\ell_e,\ell_e+1\}.
```

Call an edge with the extra position a tree edge. Its old value is a nonzero linear form on $`I_e`$ vanishing on the private hyperplane. These old values are independent since their forms use disjoint information positions. Their number is the dimension of the old space, by summing the excesses. Thus they give a basis of old measurements, equivalently a spanning tree of the joined graph.

For each systematic basis vector $`v_i`$ only the old tree measurement belonging to its own block can be nonzero. If it vanishes, the vector is private and supported entirely on that block, by private injectivity everywhere else. Such a vector has weight at most $B$. Otherwise its weight exceeds $B$. Call it long. Two long vectors $`v_i,v_j`$ have the same tree edge precisely when a nonzero factor $a$ satisfies

```math
 \mathrm{wt}(v_i-a v_j)\le B .
```

For the forward implication take the ratio of their tree readings. The result is private with pivots in one block, hence supported there. For the converse any such difference has zero old vector, forcing equal tree edges and the same unique ratio. Test all nonzero factors. These tests identify the classes and scales, even when the two primes used different trees.

## One representative per class

Retain one leader row per long class. In the expansion of the received word, drop every short vector and replace every long vector by its measured multiple of the leader. This preserves the whole old vector. The coefficients of the original expansion are exactly the received word at the information positions.

In each true block the information positions other than the leaders form a private information set. For a tree block the removed pivot has a nonzero coefficient in its tree reading, so projecting away that pivot maps the private hyperplane bijectively onto the remaining coordinates. In each block there is a **unique** local representative of the old value one that vanishes at these remaining positions. This is the constant one plus a private vector in the true coordinates. Each leader's restriction is its old value times that representative.

Consequently, in the matrix of leader rows, every nonzero physical column is a scalar multiple of an old edge direction. Different edges give different directions because the graph is simple and vertex potentials are arbitrary. Normalize each nonzero column to first nonzero entry one. Its dot product with the new word coefficients gives the measured old value in exactly this normalization. Keep the physical names of columns in each direction.

The two representatives of one on the same edge have a common position where both private additions are zero by the [norm and reserve bound](deterministic-common-zeros-with-polynomial-check-support.md#exact-rate-and-projection). Both columns are visible there. Their separate signs do not affect visibility. No different edges can share a position. Thus intersecting supports pairs the rays uniquely. It also follows that a physical cover projects to a graph cover, since two private rows on one edge would leave a common zero.

Apply the [odd-prime triangle calculation](reading-a-coloring-through-independently-scaled-old-edge-quotients.md#build-a-chart-and-fix-the-scales) in this shared edge order. Its incidence chart depends on triangle membership, independent of the prime. Verify both edge readings through star potentials, pair the vertex values into fifteen colors, check each edge and delete twelve universal vertices. These vertices use twelve distinct colors unavailable to the rest. Any choice of twelve gives a copy of the source graph, up to a permutation of universal vertices.

For explicit matrices, elimination and all long-pair tests cost $`O(N^3)`$ field operations since the primes are fixed. The triangle and alignment computations also fit this bound using column normalization, sorting and the [star procedure](../experiments/reading_a_coloring_from_scaled_demand_quotients.py). The [receiver](../experiments/reading_graph_edges_on_scrambled_quadratic_norm_checks.py) exposes `read_cover` for arbitrary dense row bases. Its sparse entry consumes the equivalent systematic matrix. For each free site $i$ give the sparse list of $`M_{ij}`$ in $`x_j=\sum_{i\in I}x_i M_{ij}`$, including the identity on $I$. Check column uniqueness on $I$ and all other equations. This is a representation of the received matrix, with no original block annotation. The calculation of the rays and the decoded words works for every choice of information set. A small integer packing of rays has an explicit wider-array fallback.

## Complete scaled checks

The [replay](../experiments/check_the_anonymous_norm_graph_on_signed_physical_words.py) uses the published scaled table of length 32,600 per edge, with fifteen rows and a reserve of 311 or 312. The character bound also gives the weight gap here, even charging forty omitted positions. At least 39 common private zeros remain by [the independent check](conjugate-root-checks-on-the-two-demand-kernels.md). The writer chooses different spanning stars at the two primes. It clears the first reserve positions with sum-zero differences, leaves the compensating sum on the last, and uses the tail interpolation pivots. Outside the chosen star it drops one pivot with nonzero old reading and uses the corresponding unit of old value to propagate every prescribed star difference. This is a systematic presentation of the exact scaled kernels. The writer verifies each local row using the original equations, verifies the supplied words independently and then scrambles the names, signs and stream order.

| Joined graph | Positions per arm | Long rows per arm | Edge rays | Shared visible positions per edge |
| --- | ---: | ---: | ---: | ---: |
| Complete on 12 | 2,151,600 | 88 | 66 | 17,112 to 17,284 |
| Complete on 15 | 3,423,000 | 112 | 105 | 17,108 to 17,284 |
| Twelve-clique joined to a five-cycle | 4,270,600 | 128 | 131 | 17,112 to 17,267 |

All long classes had eight rows. The receiver scanned 413,743,177 nonzero entries including information identities and checked 19,493,496 nontrivial systematic equations. The three residual graphs were empty, a triangle colored $`(1,0,2)`$, and a five-cycle colored $`(2,2,1,0,0)`$ in increasing recovered vertex order. Every physical pair covered. Matrix and word digests are fixed in the checker.

Transposing two edge assignments breaks triangle agreement in each replay. On the complete graph of order fifteen, swapping recovered vertices 0 and 4 at one prime instead preserves the entire incidence chart but leaves two uncovered edges. This rival is an admissible graph identification in isolation. The shared physical names exclude it.

Signed `d5f46ecb1` contains the receiver and replays. The [Lean checks](../lean/ShortPivotsOfAScatteredGraphicKernel.lean) at `6331f8f18` verify the weight arithmetic, unique class factor, preservation of a tree reading and uniqueness of a local profile after fixing private pivots. Lean 4.19.0 and Mathlib `c44e0c8ee` passed at trust zero with warnings as errors. The character estimates, information-set argument and graphic interpretation use the mathematical proofs. The finite tests use complete scaled systematic systems. They do not materialize the production-size matrices or the SAT encoding.
