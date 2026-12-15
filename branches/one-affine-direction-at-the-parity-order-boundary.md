# One affine direction at the parity order boundary

December 15, 2026. Family 947. **Allow a single independent affine polynomial and arbitrary order.** There is a deterministic polynomial algorithm to decide the order certificate at total rank loss at most one and to recover a partition. In a growing example the full order is $`3a+3`$ while erasing that affine direction gives $`a+4`$. The variables satisfying all printed tests in this comparison are available immediately.

## Input and previous tests

Use a [recovered paired reading](one-remote-payment-for-each-missing-parity-product.md#public-decision) from the mixed quadratic equations. Each item has full coefficient vector for $`[i=b](u+v+e)`$ over $`\mathbb F_2`$ and two names, the quadratic monomials $`iu,iv`$. Let $r$ denote rank of the full vectors on subsets of the item set $E$, and $`\rho`$ the rank after projection to quadratic terms. The projected columns are the incidence columns of a graph on the names. Define $`\alpha(S)=r(S)-\rho(S)`$. This counts the dimensions killed by projection on the given span. Take $`\alpha(E)\le1`$ and an order cap $d$. Find a partition into parts using at most $d$ distinct names each, with

```math
 \ell=\sum_{P}r(P)-r(E)\le1 ,
```

or show none exists. This decision is per reading. On the [single-map promise](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) the [entry point](../experiments/one_affine_direction_in_the_physical_order_test.py) tries the at most six ordered readings and returns a qualifying certificate if found. Absence of a certificate gives no word exclusion. The theorem concerns every eligible paired reading with this rank bound. The program can also accept some inputs outside it by direct verification.

Grant the [one-loss algorithm](keeping-the-exact-parity-order-at-one-lost-dimension.md) at `51c6d5e9b`, including the two-coordinate row trials and the quotient criterion. Grant [the graphic test and bisection lower bound](bisection-at-one-lost-dimension-of-the-parity-products.md) at `8c81e90d2`. The first algorithm pays $`2^{O(d)}`$ on two parts, the graphic test requires $`\alpha(E)=0`$ and the lower bound uses growing affine rank.

I searched even-cycle matroids, elementary lifts of graphic matroids, signed graph separations, binary splits and rank perturbations. Guenin, Pivotto and Wollan, [Isomorphism for even cycle matroids I, v1, Lemma 6](https://arxiv.org/pdf/1109.2978v1#page=7), give the connectivity formula by adding one signature row. I use their rank calculation, dropping the added one in their connectivity convention. Their graph separations assume both shores connected. Here one shore need not be connected in the projection, and we must find a split under **two budgets on distinct names**. I retain the [cryptographic comparison for affine acquisition](recovering-the-activated-cubic-system-from-one-hidden-map.md#comparison-before-using-the-affine-data). A [decomposition with prescribed width](https://arxiv.org/pdf/1711.01381v3#page=2) alone leaves the label charge open. I found no direct transfer for this budgeted decision. Priority remains open.

## The possible intersection lines

Compute the finest direct summands of the full columns. Intersecting a partition with them preserves the loss and cannot increase order. Splitting each oversized summand costs at least one. Thus handle just one oversized summand, rejecting if there are more and returning the summands if none are oversized. Restrict attention to that summand, writing $E$ now for its items. If its affine dimension is zero, use the graphic test. Otherwise keep the incidence rows and **one** independent original row, obtained by testing a coefficient on which a relation of the incidence columns fails in the full system. The new representation retains all ranks and all names.

Try the earlier two-coordinate rows. They suffice if a feasible partition into at least three nonempty pieces exists. Suppose they fail and there is a valid split $A,B$. Each part must be a connected matroid on its own columns. Otherwise refining that part by its direct factors gives at least three pieces. The two spans meet in a line with nonzero vector $z$. The graphic rank calculation gives

```math
 \rho(A)+\rho(B)-\rho(E)=2-\alpha(A)-\alpha(B).
```

If both part kernels are nonzero, they contain the same pure affine line. Try it. For a nonzero projection of $z$, take $`\alpha(B)=0`$ by interchanging sides. The name graph of $B$ is connected, since components would give a direct sum. Nonzero projected intersection means names are shared, so the full name graph is connected as well.

Let $c$ be the number of connected components of the name graph on $A$, counting only incident names. Let $w$ be the number of names common to $A$ and $B$. Using projected rank equal to names minus components yields $`w+\alpha(A)=c+2`$. The projection of $z$ has positive even size $`2t`$ and is supported on the common names. It has even weight in each component of $A$. If it hits $m$ of them, then $`m\le t`$. Every other component must touch $B$ too. Therefore

```math
 2t+c-m\le w.
```

If $`\alpha(A)=0`$, then $`c=1`$ and $`w=3`$. Otherwise $`w=c+1`$ and $`2t-m\le1`$. In either case $`t=1`$. **The projection uses exactly two names.** Try all unordered pairs of names with either bit in the added row, retaining vectors in the full span. Together with the pure line this is at most $`1+2\binom{v}{2}`$ trials for $v$ names.

## What the quotient leaves to assign

For each candidate $z$, work modulo its line. Compute the finest direct factors of the quotient, including projected zeros as singleton factors. In a split along the guessed line the two images are disjoint, so every factor must stay together. Conversely any assignment of whole factors to two sides has intersection upstairs contained in that line. Thus it suffices to meet the two name budgets. The original component is oversized, so any successful assignment uses both colors.

Let $D$ be the support of the projected vector. For $`|D|=2`$ precharge both names to **both** sides. A real solution along this line pays for them both. Overpayment on a wrong trial is harmless. Identify the two names of $D$ in the projected graph, so that the projected vector vanishes, and keep loops as zero incidence columns. For a pure line take $`D=\varnothing`$ and keep the original name graph. The resulting incidence rows are a projection of the full quotient. The residual kernel dimension is at most one. In the pure case the full quotient has lost a dimension and the projection has lost none. In the other case each has lost a dimension.

The following count is the reason the assignment step stays polynomial.

1. A quotient factor is exceptional if projection to this incidence representation kills a nonzero vector of its span. At most one factor is exceptional, since the summands are direct. Remove it temporarily if present.
2. On each remaining factor projection preserves rank on every subset. Its graph is connected, including the case of one loop on one name. Otherwise it would be a direct sum.
3. Make the bipartite incidence graph between the remaining factors and their names in the identified graph. Join each distinct pair once. Write $O$ for its number of edges, $v$ for its name count, $f$ for its factor count and $c$ for its component count. Each factor has rank its own number of names minus one. By directness their total rank is $`O-f`$. Their projected union has rank $`v-c`$ since connected factors give the same component count in the two graphs. Hence the cycle rank is

```math
 O+c-v-f\le1-\#\{\text{exceptional factors}\}.
```

The inequality counts the kernel on the regular summands together with the local exceptional kernel, disjoint by directness. Dropping the merged name from this incidence graph only decreases cycle rank. Thus in the original factor assignment graph, omitting $D$ from each name set, deletion of **one factor at most** leaves a forest. Either remove the exceptional factor or, if there was none, a factor on the sole cycle. Isolated names touched only by a removed factor still have to be counted.

Try no removal and then single factors until the remaining graph is a forest. Any such removal works. Set its color to red by exchanging colors, and mark each of its incident names red. Root each tree. A factor transmits its color and the two counts of closed names below it. A name transmits the union of colors already touching it and those two counts. Combine children by adding counts and taking the union of colors where a name is involved. Close a name once its last incident color is known, charging one for each of red and blue present. Combine the tree totals additively. Keep one realizing choice per state, discarding counts above $`d-|D|`$. The number of possible counts in either direction is at most the input name count plus one even if $d$ is larger. Induction on subtrees gives exactly the achievable pairs of counts. All steps are polynomial. Check the final partition on the original full columns and original label sets.

[Lean 4.19.0](../lean/TwoSharedNamesAfterAParityLift.lean) checks the arithmetic in `twoNames` and `forestAfterException`. In the latter, `extra` counts the exceptional factors and `remainder` is that count plus the regular kernel dimension. With `--trust=0 -DwarningAsError=true` only standard axioms are used. The graph and rank arguments are above.

## A quotient with many overlapping names

Here is a reason to allow the exceptional factor. Use one selector $x$ at one throughout, so the edge $uv$ of a graph on target bits represents $`x(u+v+e)`$. Its names are $`xu,xv`$ and its extra coefficient is $e$. For $`a\ge2`$ take terminals $p,q$ and these items.

* Put a direct edge $D$ with shift one and three internally disjoint paths $R,S,T$ between the terminals with all shifts zero.
* In order, use $`a+1,1,2a`$ internal names on the three paths. Attach an odd triangle at each of the first $a$ internal names of $R$, using two fresh names and one shifted edge per triangle.

With $`z=xp+xq`$, the sums along the three paths are $z$, the direct edge is $`z+x`$ and each triangle sums to $x$. Every dependence takes whole units among these paths, the direct edge and the individual triangles. Inspect the fresh names on each triangle, then the path interiors. Hence all relations are exactly the zero sums of those unit vectors. They make one direct summand, since pairs of like sums and triples of distinct sums give minimal relations joining all units.

Modulo $z$ the paths are three separate circuits. The direct edge and triangles together form one further factor, with common sum $x$ per unit. Dropping the two terminal names leaves two factors sharing $a$ names, with all other incidences pendant. This gives cycle rank $`a-1`$, checked arithmetically in `excess`. The direct edge and triangles form the exceptional factor. Its removal leaves a forest.

The minimum order at allowance one is **exactly** $`3a+3`$. Take $R,T$ together and the remaining units together. Each side uses $`3a+3`$ names, and they meet in the line of $z$. To prove minimality, let $s$ count units split across parts. Let $`r_j`$ be the rank of the unit sums of all whole units in part $j$. Subtracting nullities gives

```math
 \ell=s+\sum_j r_j-2.
```

The direct edge cannot split. Two or more splits cannot fit because at least one unit with a different sum remains if there are only two splits. At one split, all three sum types remain. The rank sum can be at most two, so all remaining units lie in one part. Of the $`5a+4`$ total names this loses at most $`2a`$ private names. With no split and rank sum at most three, some part uses one sum type alone. To have order at most $`3a+2`$, one cannot put all three paths together, since they use $`3a+4`$ names. Thus some rank-one part must consist of a proper nonempty subset of the paths. Indeed with three parts of rank one the three types are separated, and with two parts a rank-one side of any other type leaves the paths together. The opposite part contains all triangles, the direct edge and at least one path. It already needs $`3a+2`$ names before that path adds a private one. This proves the lower bound.

At zero shifts the triangles split off as graphic summands. The remaining four parallel routes have loss equal to split routes plus parts with a whole route minus one. Keeping the direct edge, $R$ and $S$ together and breaking $T$ into single items attains $`a+4`$. Keeping $T$ whole would itself need $`2a+2\ge a+4`$ names. Breaking $T$ uses the single loss and requires keeping the rest together. Thus the gap is $`2a-1`$. Both inputs have the easy word $x=0$ with all targets arbitrary.

## Physical checks

[The replay](../experiments/check_single_affine_parity_order_on_measured_lists.py) printed the following lists using the [sparse mixed entrance](../experiments/reading_triangle_components_before_a_physical_pin.py). Every scope puts its selector at $x$ and is unique. The star of quadratic names contains no triangle, so [cubic cancellation](bisection-at-one-lost-dimension-of-the-parity-products.md#realizing-the-list-with-one-hidden-deletion) excludes any new corner. On each print the checker recovers the maximal list, accepts the displayed order, rejects its predecessor, and lifts and scores the all-zero old word against all original equations.

| Graph on names | Printed bits | Rows | Full order | Order ignoring shifts |
|---|---:|---:|---:|---:|
| Four disjoint odd triangles | 4218 | 4777 | 6 | 3 |
| Four paths with one extra common name | 1138 | 1302 | 5 | 4 |
| Complete graph on four names | 346 | 401 | 4 | 4 |
| Same, first edge shifted | 346 | 401 | 3 | 4 |
| Two attached odd triangles | 6276 | 7091 | 9 | 6 |
| Nine attached odd triangles | 200281 | 223706 | 30 | 13 |

The disjoint triangles need a pure line. The four paths use one common internal name on two of them with opposite shifts, so their line projects to the terminal pair. Both fail the earlier pair-row test at the displayed cap. The two complete-graph prints show that keeping the extra coefficient can also decrease the order. The largest attachment test needed one fixed factor at the successful line, reached after $166$ line trials. A separate $49$-bit general affine control processes all $58$ equations at order two.

For each of the $729$ absent, positive or shifted edge patterns on four names, all three tested orders agreed with exact partitions using truth-table ranks. Another $4096$ decisions on complete five-name and sparse five- to seven-name graphs agreed with the earlier exponential reader. All $120$ translation and reordering tests passed. These comparisons price certificates. The [signed-conjunction solver](a-common-signed-conjunction-on-parity-paths.md) concerns a different operation. Neither a new decision procedure for general witnesses nor a class implication follows.
