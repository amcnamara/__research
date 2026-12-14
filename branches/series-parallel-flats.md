# Series and parallel extensions at zero surplus

## SP-REALIZE. Two local replacements

There are matched binary affine-clause cores of zero surplus whose entire solution set is an affine flat and whose hidden direction matroid has arbitrarily large pathwidth. This separates the branch-width conclusion of REP-K4 from a proposed pathwidth bound.

Take an exact-flat instance and choose coordinates $`(g,z)`$ at a site so that every old solution has $`g=0`$ and the hole is (1,0). The hidden site bit is $`z`$. Such a chart exists by ISO-LABEL. Introduce one new variable $`t`$ and replace that site by two binary truth pairs. Every new pair must differ from 00.

| Extension of the represented direction | First truth pair | Second truth pair | Site bits on solutions |
|---|---|---|---|
| Parallel | $`(z, 1+t+g)`$ | $`(1+z+g, t+g)`$ | $`z,z`$ |
| Series | $`(1+g,t)`$ | $`(1+g,1+t+z)`$ | $`t,t+z`$ |

For the parallel replacement at $`g=0`$, both clauses hold exactly when $`t=z`$. At the old hole, the clauses require opposite values of $`t`$. For the series replacement at $`g=0`$, both clauses always hold. At the old hole they again require opposite values. Consequently every new solution projects to an old one, hence has $`g=0`$. Conversely the claimed extensions of every old solution are feasible. The new solution set is an affine flat. Duplicate coordinate columns give a parallel extension. Replacing $`z`$ by a free pair whose sum is $`z`$ gives the series extension, by the dual representation or directly by its cycle dependencies. Indeed in a dependency the new pair has equal coefficients, and that common coefficient replaces the old one.

Full matching at zero surplus is preserved. Keep all other old independent representatives, leaving one old quotient dimension, and pass to the quotient by the span of their normals after introducing $`t`$. The images of the normals of $`g,z`$ span the old one-dimensional quotient, because the old representative at this site lay in their span. In the parallel case both new normal spaces contain $`t+g`$, while $`z`$ from the first and $`z+g`$ from the second cannot both project to zero. Select one nonzero old image and the $`t`$-bearing direction at the other site. In the series case the two spaces project to the spans of $`(g,t)`$ and $`(g,t+z)`$. If $`g`$ is nonzero in the old quotient choose it on the first site and $`t+z`$ on the second. Otherwise $`z`$ is nonzero there, and $`t`$ and $`t+z`$ are independent. Independent representatives may be taken from the displayed binary literal normals themselves, because the nonzero determinant of two chosen combinations expands into determinants of literal pairs.

Begin with the coloop given by the single truth pair $`(1,z)`$, and use independent direct products as desired. In particular all graphic networks built by duplicating or subdividing a nonloop edge are attainable, with input length polynomial in the number of edges. All operations are explicit substitutions of affine forms and no coefficients exceed a bit. [Affine chart construction](isotropic-flat.md)

## SP-PATH. An explicit unbounded family

Let $`T_{h}`$ be a full rooted ternary tree of height $`h`$. Form a graph by adjoining a vertex joined to every vertex of $`T_{h}`$. Start with the spoke to the root. To add a child at $`v`$, duplicate the spoke from $`v`$ to the new apex and subdivide that duplicate once. This creates the child spoke and the parent-child edge. Thus every such graphic matroid occurs as the direction of an actual zero-surplus core by SP-REALIZE.

Use the spokes as a basis. Its binary fundamental representation is $`[I \mid N]`$, where $`N`$ is the vertex-edge incidence matrix of $`T_{h}`$. The bipartite graph of $`N`$ is the tree with every edge of $`T_{h}`$ subdivided once. For any partition of matroid elements, the two crossing rectangular submatrices of $`N`$ have rank sum equal both to the matroid connectivity and to the binary rank of the cut adjacency of this subdivided tree. For the matroid calculation remove the identity columns on each side by pivoting, and subtract the full rank from the sum of the two side ranks.

In every linear ordering of the subdivided tree some prefix cuts at least $`h`$ tree edges. Induct on height. The height-one tree has an edge. For greater height take the three disjoint child subtrees. In the restriction of the ordering to each child subtree there is a prefix with at least $`h-1`$ crossing edges internally. When the middle of these three prefix times is reached, an earlier subtree already contains a processed vertex and a later one still has an unprocessed vertex. The path between these vertices avoids the middle subtree, supplying an additional crossing edge. Times can be chosen at actual vertex positions and are distinct.

The cut graph has maximum degree four. Greedily choosing a crossing edge and removing all other edges incident with a neighbour of either endpoint deletes at most 32 edges per choice and gives an induced matching. Its diagonally matched rows and columns form an identity submatrix of the cut adjacency. Thus this cut has binary rank at least $`h/32`$. Every hidden order has unbounded prefix connectivity along the family, although the surplus stays zero. Repeated spokes remain nonloops and the graph example requires no loop extensions.

This rules out inferring bounded pathwidth from bounded surplus. The examples themselves have known descriptions. They direct polynomial-time hitting research toward branching tree decompositions, or toward algorithms that use the visible clause syntax directly.
