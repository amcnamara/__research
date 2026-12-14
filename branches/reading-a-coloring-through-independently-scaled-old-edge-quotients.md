# Reading a coloring through independently scaled old edge quotients

December 14, 2026. The [block-image calculation](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md) gives a scaled basis of the old space and projects each supplied word in the same scales. The labels can have different nonzero factors at the two primes. Here the starting data at each prime are precisely that space and that projected word. This additional step converts their joint zero test to an actual three-coloring on a recovered copy of the old graph.

If the edge labels are shared, **the input suffices**. If the two arms are scrambled independently, some relative alignment information is necessary even when twelve universal vertices already correspond. The underlying graph can be reconstructed on each side separately, while an incorrect pairing of two correct vertex charts changes whether the supplied pair covers.

## Which labels must correspond?

In the second model the reader names an edge of the recovered ternary graph. The reply is the name of the same unoriented edge in the quinary chart. Both are labels in the received lists. The unknown correspondence is induced by a graph isomorphism. There are no additional reports about signs, endpoints or vertex names.

First fix the requested names **before seeing the two words**. The spaces can be used. A single list must permit an exact answer for all later pairs, including a checked coloring when they cover. If $n$ is the order of the join, the sharp worst-case number of requests is

```math
 B(n)=
 \begin{cases}
 \lceil 2(n-1)/3\rceil & 12\le n\le15,\\[0pt]
 \max\{n-13,\lceil(n+10)/3\rceil\} & n\ge16.
 \end{cases}
```

For instance, all 105 edges of the complete graph on 15 vertices need just ten matches. At order 28 the worst price is 15. When labels are already shared these matches use the identity at no additional access cost. This theorem prices the stated preselection rule. Seeing the words first changes the operation.

## The actual odd-prime data

Use the [twelve-clique join](a-common-zero-after-reindexing-the-two-demand-systems.md) and its [repeated padding](certifying-linear-check-support-at-both-demand-primes.md). The $d$ graph coordinates are scaled edge differences. One padding class has arbitrary scalar, and the other class is identically zero. There are $`128d`$ copies of the free scalar at three and $`127d`$ copies at five. Every copy can have its own nonzero scale. The total length is $`256d`$ at each prime. The scalar class must be nonzero in each word for an old cover.

Normalize every nonzero generator column by its first nonzero entry, dividing the supplied value at that column by the same element. Check that zero columns report zero, and repeated normalized columns have identical values. The single repeated ray identifies the free scalar. Simple edges give distinct rays since the graph potentials are arbitrary. The graph is connected, so their rank is $`n-1`$. Including the independent free scalar gives rank $n$.

Grant labelled realization on binary standard forms as in [the earlier graphic reader](graphic-row-syndromes-on-the-growing-girth-pivot-source.md) and uniqueness up to relabeling of the three-connected graph. Indeed a spanning tree basis gives the paths as the supports of the transformed columns. The further tasks are to measure their coefficients over two odd fields, transport a specified pair and decide what happens to the correspondence when labels are withheld. The [executable](../experiments/reading_a_coloring_from_scaled_demand_quotients.py) uses a direct realization for this join.

### Build a chart and fix the scales

Three distinct edge columns are dependent exactly on triangles. A forest gives independent columns by taking a leaf. For each pair, enumerate the rays of their span with both coefficients nonzero and look for a third received edge. This gives all triangle completions. An edge lies in $`n-2`$ triangles precisely when both its ends are universal.

Choose any triangle of such edges and label its vertices $`a,b,c`$. Each triangle on edge $`ab`$ gives two other edges $`ax,bx`$. For $`x\ne c`$, only $`ax`$ belongs to a triangle with $`ac`$, since $c$ is universal. This gives the full star at $a$. Each other vertex pair gives an edge exactly when its two spokes have a triangle completion, which also names the edge. Check every column and the star rank.

Set the vector potential of $a$ to zero and that of $b$ to the normalized ray of $`ab`$. For every other vertex $x$, choose the multiple of the $`ax`$ ray whose difference from the vector at $b$ is on the $`bx`$ ray. There is exactly one, by independence of the two spokes and the triangle relation. Apply that same multiplier to the normalized reported value at $`ax`$. For every edge verify the difference of its vector potentials is a nonzero multiple of its column and the difference of its scalar values is the very same multiple of its reported value. These tests certify compatible odd-prime potentials. They can differ from the original potentials by a global nonzero scalar and a translation at each prime. Both preserve the equalities relevant here. The ray search takes $`O(qd^2)`$ candidate rays, each with the displayed generator height.

With aligned vertices, pair their potentials to obtain 15 colors. Check that every edge has distinct ends in this coloring. Remove any twelve universal vertices. Their twelve colors cannot appear elsewhere. Rename the remaining colors by at most three names and check every edge in the induced graph. This is a copy of the original graph, since any two choices of twelve universal vertices are related by a permutation of universal twins. The algorithm does not recover external vertex names absent from the input.

## Constructing the preselected correspondence

Let $u$ count universal vertices and put $`w=n-u`$. Each of the two types is recognizable in either chart. A vertex gets the set of query numbers incident to it. Distinct sets within its type determine the vertex across the two arms. In particular a labelled two-edge path fixes all three of its vertices.

If $`w=0`$, the graph is complete. Above 15 vertices no supplied pair covers. Otherwise use disjoint two-edge paths. Leave at most one vertex unnamed. If two are left attach one to an already identified vertex by one more request. This costs $`\lfloor 2n/3\rfloor`$.

For $`w\gt0`$ necessarily $`w\ge2`$. If $`u\ge15`$ a cover is impossible. If $`u=14`$, the remaining vertices must all have the same paired color and no edges among them. Check the two constant classes directly. The nine path requests on the clique suffice and any remaining bijection is valid.

Suppose $`u=12`$ or $`u=13`$. Match all but one nonuniversal vertex by one contact to a universal vertex each. These distinguish both endpoints by type. Use fresh universal vertices until all have been touched. On the unnamed universal vertices repeat the path construction. With $`h=w-1`$ contacts, this costs

```math
 h+\left\lfloor\frac{2\max(u-h,0)}3\right\rfloor
 =\max\left\{w-1,\left\lceil\frac{2u+w-3}3\right\rceil\right\}.
```

Use the signatures to identify the vertices, and verify that this bijection carries the entire edge set onto the right edge set. This gives the upper bound in all cases.

## Why an unlabelled graph is not enough

On the complete 15-vertex join, give three of its vertices the pairs $`(0,0),(1,1),(0,1)`$ and use the other twelve pairs on the clique. All colors are initially distinct. Permute the quinary identities of the first two vertices. There are now 13 colors, and two edges have common zeros. All twelve chosen clique vertices keep their original identities. Both identifications are graph isomorphisms. Each arm retains its **entire** observed space and reported word.

Here is why this also respects the first-nonzero observation in the block-image construction. In one arm consider all vectors constant on each block off its old-zero set, and zero on that set, with the free pads temporarily independent. Call this space $U$. The new subspace $N$ meets $U$ only at zero by interpolation and the local exclusion of nonzero constants. Write $O$ for the old subspace of $U$. Restricting the full checks to $U$ gives the whole annihilator of $O$ there. In fact any such functional extends by zero on $N$ and then to the full ambient space. A basis of restrictions lifts to independent checks and can be completed with checks restricting to zero.

On edge positions the annihilator contains the oriented circulations, with a basis of triangles at a universal star. The free pads use ordinary differences with a reference pad. Choose those restrictions first. The local scale read on an edge is its coefficient in the first restriction with nonzero coefficient there. Now change the hidden vertex identification by an automorphism, transport the restrictions, and change the sign when the new endpoint order reverses. Both that coefficient and the old edge difference pick up the same sign. Their product stays fixed at each observed index. This works simultaneously for every old generator and the given word, and all pad restrictions stay fixed. Thus two different identifications arise even with this measurement rule. This observation concerns the projected interface. No equality of the preceding full check matrices is asserted.

## Sharpness before the words

For a complete graph of order 12 through 15, two isolated vertices of the marked graph can be exchanged, and so can the endpoints of an isolated marked edge. Any such transposition can change the answer for a later pair. Put the first two colors of the preceding example at the exchanged vertices, put the third at another vertex and use distinct colors for the rest. This also works at order 12. Hence at most one vertex can be isolated. At most one degree-one vertex can lie on each marked edge. Counting degrees gives the first lower bound.

For $`n\ge16`$ use the join of a universal clique of size $`u\in\{12,13\}`$ with $`w=n-u`$ independent vertices. This is itself a join with twelve universal vertices. Every within-type permutation preserves the graph. At most one vertex in each type can remain untouched. An isolated marked edge with both ends universal is likewise forbidden. For a transposition among universal vertices use the three colors above on that clique, complete its colors distinctly, and put an unused color on the independent set. For a transposition among independent vertices, leave $`(0,0)`$ and $`(1,1)`$ available to them and include $`(0,1)`$ on the clique. The exchanged pairing then creates a collision. In each example the two worlds agree on all preselected matches and on the same two scaled inputs.

Write $h$ for the number of contacts and $k$ for marked clique edges. Then $`h\ge w-1`$. At most $`h+k`$ universal vertices have marked degree one. Counting incidences at the universal vertices gives

```math
 2(u-1)\le (h+2k)+(h+k)=2h+3k.
```

Thus $`h+k`$ is at least the cost of the earlier construction. Taking the larger value for 12 and 13 yields $`B(n)`$. This reasoning also allows collecting matches adaptively before the words. Fix the transcript on one labelling first and use the unnoticed transposition on that transcript. The negative is about the **given pair**. Both underlying graphs are colorable, so it cannot distinguish existence.

## Checks

The [finite test](../experiments/check_edge_matches_for_independently_scaled_old_quotients.py) at `e6684c8ce` constructs ten pairs of full projected lists, each with its repeated scalar and all zero pads. The inputs to the graph reader are only mixed rows and values. In the tests with rival identifications the checker also verifies the transported circulation restrictions and every observed quinary edge column. The following counts refer to one prime.

| Vertices | Universal | Positions | Requests | Observed collisions upon exchange |
| ---: | ---: | ---: | ---: | ---: |
| 15 | 15 | 26,880 | 10 | 0 to 2 |
| 19 | 13 | 39,936 | 10 | 0 to 2 in either type |
| 28 | 12 | 66,048 | 15 | 0 to 2 in either type |
| 16 | 14 | 30,464 | 9 | 0 to 0 for the repeated color |

The remaining controls include the shared 15-vertex chart, rejection of a complete 16-vertex join, a failed repeated color, and the join on a five-vertex path. The checked colorings use at most three colors after deletion. All 118,283 degree-count trials through order 60 passed. The [seven Lean lemmas](../lean/TrustedEdgeMatchesForTwoScaledQuotients.lean) check the counts from the incidence bounds, construction costs and the maximum, at Lean 4.19.0 trust zero. The combinatorial and scale arguments are outside these declarations. Both tests ran from a clean signed archive. No raw placement or full physical extension was used here.
