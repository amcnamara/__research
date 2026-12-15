# Bisection at one lost dimension of the parity products

December 15, 2026. Family 947. **Recognizing the exact order at one lost dimension is NP-complete on the paired lists.** The hardness persists after printing as one mixed quadratic system, even with a known solution, one hidden deletion, an explicit decomposition with every cut of rank one and the relevant intersection line disclosed. On the other hand, with zero affine rank the same order question takes deterministic polynomial time. This includes every reading with hidden deletion budget zero.

## Decision and comparison

Use the [mixed quadratic input](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and its [ordered readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). A maximal paired list $H$ has two forbidden corners per scope and their sum is one item $`[i=b](u+v+e)`$ over $`\mathbb F_2`$. Here $i,u,v$ are distinct bits, the labels of the item are the quadratic monomials $`iu,iv`$ and its vector retains **all** coefficients, including the constant. Let $r$ be rank on the vectors, $T$ the set of items and $w$ the number of distinct labels used by a subset. For input order $d$ decide whether there is a partition $`\mathcal P`$ with

```math
 \max_{C\in\mathcal P} w(C)\le d,\qquad
 \ell(\mathcal P)=\sum_{C\in\mathcal P}r(C)-r(T)\le 1 .
```

On a listed input this has a polynomially checkable certificate. On promised mixed inputs consider the same test on any of the at most six recovered readings. Apply the [public chart](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) before checking the certificate. Every reading gives the same verdict in the reduction. There is no need to decide membership in the physical promise.

The [one-loss test](keeping-the-exact-parity-order-at-one-lost-dimension.md) at `51c6d5e9b` takes time $`2^{O(d)}`$ times a polynomial. The [several-loss test](exact-parity-parts-after-several-rank-losses.md) at `015b12dfa` also charges the order. Both results are granted, including the comparison with matroid splitting. The [hidden quadratic comparison](recovering-the-activated-cubic-system-from-one-hidden-map.md#comparison-before-using-the-affine-data) with extended-affine and polynomial isomorphism methods is unchanged. We may even give the entire activated list and the old coordinates.

I checked minimum bisection, balanced partition with replicated labels, graphic matroid separations and binary splitting. Grant the Simple Max Cut reduction of Garey, Johnson and Stockmeyer, [1976, Theorems 1.1 and 1.2](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/JohnsonDavid2.pdf#page=3), [journal record](https://doi.org/10.1016/0304-3975(76)90059-1). For a simple graph on $`m\ge 2`$ vertices and a required cut size $R$ between zero and its edge count, add $m$ isolated vertices and complement. Every old cut extends to a bisection, with crossing size in the complement equal to $`m^2`$ minus the old cut size. Thus it suffices to encode an upper bound $`K=m^2-R`$ on the crossing size of a bisection in a simple graph $G$ on $`n=2m`$ vertices. Here $`0\le K\le |E(G)|`$. The residual issue is to realize item cohesion by **rank alone** while charging genuinely shared monomials only once per part. I found no prior theorem for this conjunction on measured products. Priority is open.

## Making a path indivisible

Take three distinct old variables $x,p,q$. For every graph edge create six fresh ports, each used once at each incident vertex. A port is an old Boolean variable $u$ with a local shift $`\sigma_u`$, zero at one end of the edge and one at the other. Set

```math
 M=\max\{1,|E(G)|,5\Delta(G)\},\qquad
 m_i=M+\deg_G(i),\qquad L=3M+2 .
```

At vertex $i$ pad the list of $`6\deg_G(i)`$ ports to length $`m_i`$ with private ports. Use shift zero on the private ports and on $p,q$. Place $p$ before the list and $q$ after it. For consecutive entries $a,b$, use a fresh variable $h$ and these three items, in order,

```math
 a(x+h+\sigma_a),\qquad h(a+b),\qquad b(h+x+\sigma_b).
```

Their sum is $`(x+\sigma_a)a+(x+\sigma_b)b`$. Summing along any path therefore gives the same nonzero vector $`z=xp+xq`$.

Every dependence takes all or none of each triple, by inspecting the two private monomials $`ha,hb`$. At each shared port, the two contributions $`xu,(x+1)u`$ are independent on coordinates $`xu,u`$, so the two segments meeting there in **each** path are selected together. At a private port the coefficient of $`xu`$ suffices. The relations are precisely the even unions of whole paths. In particular they are independent of $G$ for fixed path lengths. From any basis of the relations one can recover the paths by grouping equal columns in that basis. Two different paths are distinguished using either one with a third path.

For $S$ a nonempty set of paths, write $`T_S`$ for their items. The two end labels are common. A path contributes $`m_i`$ central labels and $`2(m_i+1)`$ private labels. Only internal edges of $S$ cause double counting, by six each. Writing $`\delta S`$ for the cut and $`E(S)`$ for the internal edges,

```math
 w(T_S)=2+\sum_{i\in S}(3m_i+2)-6|E(S)|
       =2+L|S|+3|\delta S| .
```

Take $`d=2+Lm+3K`$. Since $`L\gt3K`$, a part holds at most $m$ whole paths. To exclude cheaper pieces of paths as well, let $s$ count split paths and $j$ count parts containing at least one whole path. A part containing $c$ whole paths has nullity $`\max(0,c-1)`$. Thus

```math
 \ell=(n-1)-(n-s-j)=s+j-1,\qquad n\le s+jm .
```

With allowance one and $`m\ge2`$ these inequalities force $`s=0,j=2`$. Both sides contain $m$ paths. Either side fits exactly when at most $K$ edges cross. Every bisection meeting this bound gives exactly one unordered successful partition.

Each two-sided whole-path split has span intersection $`\langle z\rangle`$ by dimension and the common sum. A tree joining arbitrary binary trees on individual paths by a binary tree on the paths has cut rank $`r(A)+r(T\setminus A)-r(T)=1`$ throughout. Indeed each cut takes whole paths or detaches part of a single path. Even disclosing that tree, the line and a basis of all relations leaves the label assignment to the two parts.

One can count exactly what the [extra-row interpretation](exact-parity-parts-after-several-rank-losses.md#comparison-and-invariant) sees. A new binary row has a parity on each path. Two rows represent the same class modulo the old row space if and only if their path parities agree up to simultaneous complement, by orthogonality to the even unions. A nonconstant pattern leaves as relations the even unions **within each parity**. A parity group with at least two paths forms one direct summand, because any two whole paths in it form a minimal dependence. A singleton group leaves the other group oversized. Constant patterns retain the original oversized summand. Thus the successful row classes are in bijection with successful bisections. Each class has $`2^{r(T)}`$ rows.

## Realizing the list with one hidden deletion

For every item insert both forbidden corners of that selector and parity. All scopes are distinct. The polynomial of an individual corner has cubic coefficient one on its own scope. A new corner in their span must have an existing scope, and its difference from an original corner there is a sum of paired products, by cubic cancellation. Every such sum has even weight in the quadratic coordinates. Changing one, two or three corner bits changes respectively one, two or three quadratic monomials, each opposite its changed bit. The only even nonzero case is two changes. Quadratic labels are bipartite between $x$ and the segment variables $h$ on one side and all list entries on the other. So the monomial joining the two endpoints of a selector never occurs. The changed bits must be exactly those two endpoints. This is the other corner already inserted. The list is maximal.

Use the full list as the [hidden spanning sublist](one-remote-payment-for-each-missing-parity-product.md#public-decision), with low word zero and deletion $`\{x\}`$. Each forbidden corner has its selector one. On the middle product the endpoints disagree, and on either outer product only one endpoint remains after deletion. The required bound of at most one agreement holds. The all-zero old word satisfies every product. Add two unused old sites **first**, print the full activated system, and lift the zero word by the structural equations. All counts and dimensions grow polynomially. The only linear basis ambiguity acts on the unused plane. Old translations preserve scopes and induce invertible changes of polynomial coordinates. The quadratic labels and all full ranks persist on every recovered list.

Projecting just to the quadratic labels identifies the two contributions at every shared port. Summing the two prefixes up to such a port gives the linear polynomial $u$. All lower coefficients are supported on these ports. Thus the affine rank, meaning $`r(T)`$ minus the rank of the quadratic projection, equals $`6|E(G)|`$.

With **zero** deletions, translate the low word to zero. For each pair present in the hidden sublist, the selector must be one and the two endpoint bits must disagree in each corner. Otherwise one of the two corners agrees with the low word at least twice. Every such pair therefore sums to a homogeneous quadratic. They span the public product space since a sum with zero cubic coefficients must use whole hidden pairs. Projection to the quadratic coefficients is injective. Translation preserves this property. This proves that the constructed edge-bearing instances require exactly one deletion.

## A polynomial test when affine rank vanishes

The [reader](../experiments/one_rank_dimension_on_graphic_parity_names.py) first checks equality with the rank of the incidence projection. In this case it is safe to use the graph on names with an edge per item. All subset ranks are the graphic ones. Use the [earlier pair-row test](keeping-the-exact-parity-order-at-one-lost-dimension.md) unchanged. Compute the finest direct summands. Intersecting a proposed partition with the summands preserves the loss and cannot increase order. At most one summand can be oversized since splitting one costs at least one. Return the summands if all fit and reject if two are oversized. On the unique oversized summand, a solution with three or more parts is detected in polynomial time by the two-coordinate row trials. Accept any such success.

It remains to find a two-way split. The graph of this summand is connected. Moreover, each side must be connected on its incident names. Refining a disconnected side into its connected pieces would preserve the loss, giving at least three parts. Since the graphic rank of a connected side is its number of names minus one, loss one means **two names in common**.

Try every pair of names. Delete them from the graph and group each remaining connected component with its incident edges to the pair. Such a group must stay on one side, since no other name can be shared. Treat a direct edge on the pair as a separate group of size zero. Assign groups in sequence. Remember how many outside names have been assigned to the first side and which of the two special names each side has touched. The second count follows by subtraction. Require both counts at most $`d-2`$ and both names touched on each side. This is a polynomial subset sum with four flags and at most the number of names plus one possible counts. A successful assignment has loss at most one even if a side were disconnected, by the graphic rank formula. Each accepted partition can be checked on the original full vectors. This covers all zero-affine cases with no restriction on order.

## Checks and scope

[The checker](../experiments/check_bisections_of_path_products_on_mixed_equations.py) uses the disjoint union of two double edges and a four-cycle, with one shared port per edge. In both graphs every vertex has one path of nine products. They are small comparisons before the sixfold padding. Both have $21$ old sites and $36$ products. The reader starts from $12204$ bits and $13743$ equations after the [sparse affine mixing](../experiments/reading_triangle_components_before_a_physical_pin.py), regenerates the list, lifts the zero word and checks every original row. Both recovered ranks are $33$ with shifts and $29$ without. The pair-row trial at order $16$ misses both shifted tests.

| Graph | Successful row classes at 16 | At 17 | Minimum order | Minimum with shifts removed |
|---|---:|---:|---:|---:|
| Two double edges | 1 | 1 | 16 | 6 |
| Four-cycle | 0 | 2 | 17 | 26 |

With the shifts removed only the signs change, on the same labelled products. The two resulting prints give opposite changes in the exact optimum. The shifted optima also survived $32$ translations with item reordering per graph. With padding, a path graph on four vertices gave $83$ old sites and $150$ products of rank $147$ projecting to $129$. At $830418$ physical bits and $925701$ rows the exact thresholds $66,69$ gave zero and one successful class respectively. The threshold tests enumerate every extra-row class on these examples.

For all $64$ simple graphs on four vertices and the cycles on six and eight vertices, all $272$ padded thresholds agreed with direct counts of unordered bisections. For all $1024$ graphs on five names, the polynomial algorithm agreed with `51c6d5e9b` at each order two through five. The prior [four-triangle fan](keeping-the-exact-parity-order-at-one-lost-dimension.md#independent-checks) requires the pair separator step for the tested basis, including its direct edge. Five triangles fail at the same order.

[Lean 4.19.0](../lean/OneLostDimensionOnBisectionPaths.lean) checks the cancellation and path identity, the exclusion of split paths from the numerical bounds and the balanced-size equivalence with `--trust=0 -DwarningAsError=true` using only standard axioms. The rank construction, reduction and algorithm are arguments above. No physical solution requires this order certificate on the reduction. It leaves the more general witness question and the class objectives open.
