# Aligning private rows to graph rays with no block names

December 14, 2026. A physical cover is a pair of words in the two received kernels with no simultaneous zero. On the graph instances of the [deterministic norm construction](deterministic-common-zeros-with-polynomial-check-support.md), an [anonymous forward reader](reading-a-coloring-without-any-pad-or-block-names.md) recovers the graph and sends any such cover to a verified three-coloring. The [inverse on known blocks](recovering-a-signed-constant-from-the-private-norm-coset.md) uses a rank test, with an all-size guarantee for a modified private generator. It still takes the block sets as input. Here we remove that requirement.

**From the two check matrices alone one can output a graph and translate a supplied three-coloring on that graph into a physical cover in deterministic polynomial time**, under the mixed-rank condition of the inverse. This holds at every production size for the [deterministic change of signs](recovering-a-signed-constant-from-the-private-norm-coset.md#a-deterministic-sign-choice-for-all-sizes). For the original generator we obtain the same algorithm whenever the condition holds, including the complete scaled systems below. Existence in both directions for the original promised family already follows from repetition and projection, irrespective of rank.

The public exponent $c$ is fixed. We allow arbitrary row bases of the two check spaces, one common unknown coordinate permutation, and independent unknown signs at the two primes. No graph labels, coordinate blocks, correction positions, quotient maps or physical sample words are supplied. The graph obtained is a copy of the original, with its own vertex names. A coloring under an unknown unrelated naming is outside this statement.

## Remove changes at two sites first

At prime $q$, let $B$ be the block length determined by the length and $c$. The [short-difference calculation](reading-a-coloring-without-any-pad-or-block-names.md#short-differences-on-systematic-rows) gives a systematic basis, the classes of long rows, one leader per class, and the multiple of that leader to subtract from each other row in the class. Keep the short rows and the resulting differences. At all pivots except the leaders' pivots these rows still form the identity matrix. They span the full private space because they are private and their number is its dimension. Each row is confined to one true block. The old origins are used only to prove this.

On the ordinary and adjusted production tables, a row using nonzero table coefficients has weight strictly above $`B/2`$ on its tail alone, by the [frequency and reserve bounds](recovering-a-signed-constant-from-the-private-norm-coset.md#a-deterministic-sign-choice-for-all-sizes). The same holds for a shifted representative of a nonzero old symbol. On the scaled arrays, even charging forty omitted positions, fifteen sign changes and all 312 reserve positions, the lower bound is

```math
 0.62\cdot32640-40-15-312\gt32600/2 .
```

The only weight-two directions are signed differences within a reserve. Extract a basis for these directions directly from the systematic private rows. Keep their supports in a set $R$ and the actual moves in a list, without assigning any of them to a graph edge.

For clarity, a systematic private row supported only on the reserve has a single pivot and can use at most one more position, since at most one reserve position can lack a private pivot. A pure reserve support of size one is impossible. If all positions are pivots, two pivot rows in that reserve have proportional off-pivot parts because the two-site direction is their linear combination. Conversely any proportional pair gives an actual two-site difference, and must belong to one reserve. Taking differences to one representative in each class and retaining originally exposed pairs suffices. Use the other rows as the table basis. This is the [local elimination](recovering-a-signed-constant-from-the-private-norm-coset.md#detect-the-reserve) performed globally. It gives exactly the union $R$ of all reserve positions at this prime. The remaining rows restricted outside $R$ are independent, since a private word supported in $R$ can use only the eliminated directions.

## Identify the owner of every tail

Use the normalized nonzero columns of the leaders, called rays, with the [earlier alignment](reading-a-coloring-without-any-pad-or-block-names.md#one-representative-per-class). Before restricting to the tails, the two lists of rays are paired by their common positions. Write $`V_e`$ for the positions outside $R$ marked by ray $e$. Any leader active at that edge restricts to a representative of a nonzero old symbol. Hence $`|V_e|\gt B/2`$. Distinct edges have disjoint marked positions.

For each remaining private row, take its support $S$ outside $R$. Test which rays mark a position in $S$. Exactly one succeeds. Indeed for its true edge $e$ both supports lie in that block and

```math
 |S\cap V_e|\ge |S|+|V_e|-B\gt0 .
```

All rows involving table coefficients in one block therefore agree on the ray. They also meet one another on the tail by the same inequality. Overlap with one large component is sufficient, even if a reserve component has no visible name.

Assign to edge $e$ the union of $`V_e`$ and all the tail supports attributed to it. This is its whole tail. If a position there were missed by every table row, all private vectors would vanish at that position. A leader with nonzero old symbol on the edge must then have the signed nonzero constant there. This covers even a zero column of the private table. All terms are determined by the received coordinates.

## Answer the graph question

Realize both ray systems in the same edge order using the [triangle and scale calculation](reading-a-coloring-through-independently-scaled-old-edge-quotients.md#build-a-chart-and-fix-the-scales). Delete twelve universal vertices and report the remaining graph. Verify the supplied three-coloring and extend to the joined graph with twelve new colors. Represent the colors by residues at the two primes.

At each prime let $M$ be the matrix of normalized rays, with one column per edge, in leader coordinates. Its rows are independent. The reconstructed chart gives a scale $`c_e\ne0`$ for each oriented edge $`e=(i,j)`$. With vertex residues $z$, solve for the leader coefficients $w$ such that

```math
 c_e (w M)_e=z_j-z_i \qquad\text{for every edge }e .
```

This is consistent since the scaled ray space is the whole space of vertex differences. The corresponding linear combination of leaders is already a physical kernel word. It gives a zero tail on every inactive edge because the leader profiles on an edge are proportional.

On each active tail solve the [mixed square system](recovering-a-signed-constant-from-the-private-norm-coset.md#solve-for-the-linear-terms) using the rows attributed to its ray. Check the rank certificate, then add the resulting coefficients times the **full corresponding private rows**. This fills the tail while preserving the checks, including reserve sums on positions of still unknown ownership. No other tail changes. Finally process every saved two-site move, filling zero endpoints with a nonzero multiple and preserving every filled site. This makes the entire reserve union nonzero, including positions belonging to inactive edges.

The two arms need no correspondence of reserves. If a position lies in either reserve it is already covered there. Otherwise the two tails at that position belong to the same graph edge. Its endpoints have different colors, so at least one difference is nonzero, and that tail was filled. Verify both original equation systems and all coordinate pairs.

With $N$ positions and $h$ input rows in total, ordinary elimination costs $`O(hN^2+N^3)`$ field operations. The long differences, support intersections, triangle calculation and solving for all leader coefficients fit a cubic bound in $N$. The square systems have order $`O(B)`$ since the number of table rows is $`O(\sqrt B)`$ per edge. Their cubic costs sum to at most cubic in $N$. The fields have fixed size. Nothing here finds a coloring efficiently. On the modified generated family we have polynomial witness translations in both directions even after hiding the layout. A reduction from a public formula to a prepared quantum witness, recognition of arbitrary proposed generators and physical SAT extension require separate arguments.

## Complete scaled controls

The [anonymous inverse](../experiments/lifting_a_coloring_on_two_anonymous_signed_norm_systems.py) takes dense raw matrices in `recover`. Its sparse entry `read_side` takes the [same systematic representation](reading-a-coloring-without-any-pad-or-block-names.md#one-representative-per-class) as the forward reader. It starts that reader on the zero word and asks for the leader and private basis rows as well. The [checker](../experiments/check_physical_covers_after_hiding_every_norm_block.py) uses only the two matrix streams for recovery. The writer regenerates old sample words as a digest control and withholds them. For these finite responses the checker enumerates colorings of the reported graph, at most five vertices, and sends just the first valid one back.

| Joined graph and scaled table | Reported graph | Positions per prime | Minimum row overlap at three and five | Equations per prime |
| --- | --- | ---: | ---: | ---: |
| Complete on 12, modified | Empty | 2,151,600 | 14,130 and 20,328 | 2,130,084 |
| Complete on 15, original | Triangle | 3,423,000 | 14,110 and 20,316 | 3,388,770 |
| Twelve-clique joined to a five-cycle, original | Five-cycle | 4,270,600 | 14,110 and 20,316 | 4,227,894 |

Each ray acquired fifteen private table rows. The tails had length 32,288 or 32,289. All six returned words passed their received equations, a total of 19,493,496 checks. Every matched pair covered. In each word changing the first coordinate by one failed verification. All six input and output digests are fixed in the signed tests.

In the triangle case the right-arm vertex transposition exchanging zero and one preserves every triangle and permutes 26 edge names. Applied only to the table assignment, it gives no support intersection for any of the 390 moved private rows. Applied instead to the whole right chart including its private tables, it yields a new right word passing every original right equation. The left word stays fixed. The effective vertex colors for the zero tests are $`(i\bmod 3,\sigma(i)\bmod 5)`$ where $`\sigma`$ exchanges zero and one. Every edge scale is nonzero, so equality of these colors is exactly the double-zero test on differences. There are two colliding pairs, $`(0,6)`$ and $`(1,10)`$, leaving **64,577 physical holes**. The common received positions rule out this alignment before accepting any answer.

A separate control uses the longest reserve on one scaled block. Replace its final private column by minus the sum of the preceding 311 private columns within the reserve. Thus the table has zero total there and the private reserve can detach completely. This extra alteration is confined to the control. After clearing its first 311 pivots, a unit leader exposes zero reserve positions at three and one at five because $`312\equiv0\pmod3`$ and $`312\equiv2\pmod5`$. In both signed and permuted tests, 311 two-site moves give full support, starting from a unit tail that satisfies the block equations. Both final words retain the scalar one and pass the block equations. A further seven-pivot example hides a reserve behind proportional dense rows and recovers its six independent pair directions.

Signed `c6541c169` includes both entries and the checks. At `e643c2a3d` the [Lean lemmas](../lean/AnonymousPrivateTails.lean) verify the unique ray from a support intersection, visibility when all private entries vanish and the final coverage implication with two arbitrary reserve sets. Lean 4.19.0 and Mathlib `c44e0c8ee` checked these at trust zero with warnings as errors. The first declaration uses `propext` and `Quot.sound`, and the other two also use `Classical.choice`. The systematic decomposition and reconstruction algorithm above use the mathematical arguments. Production-size matrices are outside these finite replays.
