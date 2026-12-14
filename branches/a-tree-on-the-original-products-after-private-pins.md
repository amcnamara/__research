# A tree on the original products after private pins

December 14, 2026. Family 947. Synthesis for [one lost coordinate in each original component](after-one-private-coordinate-disappears-in-each-guard-component.md). A **supplied list of pairs** of affine factors suffices for deterministic polynomial search when its minimum width after restriction is logarithmic. The tree itself can be found. The solver permits a fixed number of arbitrary additional quadratic tests, or returns a simultaneous list for every single later quadratic. The code supports three specified tests.

In particular a low-width tree of the original pairs remains useful after many independent restrictions. Guards may cease to be coordinates. Some factors can even become constant. We keep them all. The missing step on general mixed inputs is finding a suitable product presentation. The receiver accepted the supplied-list continuation and retains a separate public algorithm.

## The code on pairs

Write the given product equations as $`g_i h_i=0`$ over the binary field. Keep an arbitrary system of affine equations with normal span $K$. Solve it first, reporting emptiness on contradiction. Choose a solution $`x_0`$. Work with differences from that solution. Site $i$ has the two linear observations given by the normals of $`g_i,h_i`$, taken modulo $K$. Their span $`U_i`$ has dimension at most two. A local observation pair is allowed when adding the two corresponding offsets at $`x_0`$ gives anything except $`(1,1)`$. There is no independence assumption within a pair or between different pairs.

Complete the joint normal span modulo $K$ by independent coordinate forms. Append each as a pair with a zero partner on a separate subtree. This gives an injective linear evaluation map on allowed primary differences. Each appended direction is independent of everything previously present. It adds no width. These directions matter, for example, if the final test requires two unused variables to be one.

Let $C$ be the image code on all observation slots. In the [implementation](../experiments/retaining_product_pairs_through_private_linear_pins.py) at `7c2849bc2`, the matrix $H$ of checks on $C$ is computed by taking all linear dependencies on the original observation normals together with the affine equation normals, then retaining just the observation coefficients. This spans precisely the checks, since a normal vanishes on all primary differences exactly when it belongs to $K$. Express each original coordinate form in the same full list of normals, discarding coefficients on pins, to get a linear left inverse $D$ for primary differences.

For a subset $S$ of sites put $`V_S=\sum_{i\in S}U_i`$ and write $T$ for its complement. At a tree cut use

```math
 f(S)=\dim(V_S\cap V_T)=\dim V_S+\dim V_T-\dim V_{\rm all}.
```

This is the [code state formula of Kashyap, equation (5)](https://arxiv.org/pdf/0711.1383v1#page=6). Indeed the rank of the checks restricted to $S$ is the number of slots in $S$ minus the dimension of the subcode supported there. The latter is $`\dim V_{\rm all}-\dim V_T`$. Using both sides and subtracting the total check rank gives exactly $`f(S)`$. Thus the same connectivity function is obtained on the paired columns of $H$.

Keep a partial word $y$ padded by zero on the absent slots only if its key $`Hy`$ belongs to the column span of $H$ on the other side. At most $`2^{f(S)}`$ keys survive. At leaves try all three allowed pairs including offsets. At a join add the child keys and filter by the same linear feasibility test. An actual solution passes every such test. Any word giving key zero at the root is in $C$ and hence gives the primary word $`x_0+Dy`$.

Store $`Dy`$ rather than the entire partial word. Its entries can overlap across siblings, so the join uses XOR of the primary differences. Under each key retain a basis of actual samples of

```math
 \bigotimes_{j=1}^c (1,v,q_j(x_0+v)),\qquad v=Dy,
```

where $`q_j=0`$ are the $c$ supplied quadratic tests. The [bilinear join](guarded-permissions-in-both-directions-of-a-tree-cut.md#up-to-three-tests-known-before-the-join) holds for any sum, including sums on overlapping coordinates. Every pair under the given child keys has the same resulting key. Consequently the full Cartesian product of the retained bases spans every required evaluation at the parent. The empty tensor is one. At the root the conjunction indicator is a linear functional on this tensor, so inspecting the retained samples suffices. For a later single quadratic keep the evaluations of all squarefree monomials through degree two on $v$ instead. Translation by $`x_0`$ preserves this space. The representative count equals the rank on all legal primary words, which is minimal since any missing evaluation outside a proposed span can be separated by a linear functional on the monomial coordinates.

This uses the linear information of the [archived parity intersection method](affine-overlap-cuts.md) at `878d348fa`, now with primary-word recovery for a later test. Independent choices of just one primary word per key suffice only in the absence of such a test.

## Acquiring the tree

This step uses the Oum–Seymour approximation already invoked in the archived method. Its [original proof and Corollary 5.4](https://mathsci.kaist.ac.kr/~sangil/pdf/rwdfpt.pdf#page=7) assume singleton values at most one. The required general version is stated by [Korhonen and Oum, Theorem 5.3](https://arxiv.org/pdf/2601.04756#page=9). For a connectivity function on $m$ sites with maximum singleton $b$, the algorithm returns a tree of width at most $`3k+b`$ or correctly concludes that the optimum exceeds $k$, with a factor $`2^{3k+b}`$ times polynomial work for the oracles here. The cut function above is symmetric, integral, zero at the empty set and submodular by submodularity of column rank. Here $`b\le 2`$. In particular one need not use a fixed-width exact algorithm with unspecified dependence on $k$.

The [implementation](../experiments/acquiring_a_product_tree_from_the_paired_normal_spaces.py) at `c7bae7e6b` specializes this approximation. The following details justify its clock, including when $k$ grows. Reject the width trial if $`b\gt k`$. Handle zero or one site directly. Recursively split a bag $B$ of at least two sites with $`f(B)\le3k+b`$, starting with the full set. Try a direct bisection and individual leaves whenever both child ranks meet the cap. If no leaf works then $`f(B)\gt3k`$, since removing a site changes the rank by at most $b$.

Take a basis of the columns outside $B$ by scanning in site order. Give a site one unit of weight for each of its chosen columns dependent on the preceding chosen columns together with the span inside $B$. Write $`w(S)`$ for the total weight on $S$. There are $`f(B)`$ units of weight by rank subtraction. For every $S$,

```math
 w(S)\le f(S\setminus B).
```

Indeed each counted column gives a combination of outside basis columns that belongs to the inside span. Keep just its terms from $`S\setminus B`$. The resulting vector also belongs to the opposite side, since the deleted terms and the inside span both lie there. For counted columns in $S$ these restricted vectors remain independent by their distinct last basis terms.

If a tree of width $k$ exists, some edge has more than $k$ weight on each side. A single leaf has weight at most $k$ by the displayed bound. Orient toward the side of weight greater than half when applicable. An equal split suffices, and otherwise at a sink one incident side has between one third and one half of the total. This proves the assertion since the total exceeds $`3k`$.

Enumerate the at most $`2^{3k+b}`$ bipartitions of the positive-weight sites, trying those with more than $k$ weight on each side. Seek a cut $Z$ inducing that partition with

```math
 f(Z)\lt \min(w(Z),w(\overline Z)).
```

Failure of all trials certifies width greater than $k$. On success submodularity gives

```math
 f(B\cap Z)+f(B\cup Z)\le f(B)+f(Z),\qquad
 f(B\cup Z)=f(\overline Z\setminus B)\ge w(\overline Z).
```

Thus $`f(B\cap Z)\lt f(B)`$. The same holds for $`B\setminus Z`$, so both children are nonempty and progress is strict. The [Lean step](../lean/SplittingPairedNormalSpaces.lean) at `9836fffd5` proves both conclusions given symmetry, submodularity, the weight bound and the strict inequalities. It takes the weight bound as a hypothesis.

For the constrained cut minimizations use the [integer projected subgradient calculation](switching-the-sum-of-the-received-pivot-loss-tables.md) at `8adc33309`. On the $p$ unassigned sites sort a current point of the unit cube in descending order. Use as gradient the successive differences of the cut values along that chain with the other sites fixed. Its affine form based at the empty free set minorizes every vertex by diminishing returns and equals the threshold average at the current point. Thus its dot product with the difference from an optimal vertex bounds the average cost gap from above. Try every vertex of the chain.

For $`p\gt0`$, start at zero, subtract the gradient divided by $`4p`$ and clip to the cube. Use integral numerators throughout. The gradient has squared norm at most $`4p`$ and the initial squared distance is at most $p$. Expanding the squared distance after each step and summing bounds the mean gap after $t$ iterations by $`2p^2/t+1/2`$. At $`4p^2+1`$ iterations this is below one, so some chain attains the integer minimum. An average affine minorant whose minimum exceeds the best vertex value minus one permits early certification. Any strict split permits immediate exit. With no free sites directly check the single candidate.

There are at most $m$ proper splits. For a width cap $k$ this whole search takes $`2^{O(k)}`$ times polynomial work. The evaluation then needs at most $`2^{3k+2}`$ keys per node and at most $`(n+2)^c`$ representatives per key for $n$ primary bits and $c$ specified tests. Traversing every pair of child records and performing binary elimination preserves the same asymptotic clock for fixed $c$. A width rejection means `outside`. An empty root on a valid decomposition certifies no word. These clocks apply on all inputs with a prescribed logarithmic cap. They do not require a promise on the NO instances.

## Width under private pins

For the original two spans $`A,B`$ at a cut, quotienting by a normal space $K$ changes the cut rank by exactly

```math
 \dim(K\cap(A+B))-\dim(K\cap A)-\dim(K\cap B).
```

This follows by applying dimension subtraction to the three terms of the cut function. One pin therefore increases width by at most one, and a pin already in either side's span cannot increase it.

Assume the sites belong to independent ambient groups and each group gets one private pin in its own ambient space. For an edge where a group lies wholly on one side, the contribution of its pin is zero. Independence makes the formula additive over groups. Thus a tree respecting all groups as subtrees gains at most one in width. Given independent groups and an interleaved tree of width $w$, restrict the tree to each group's leaves and suppress degree-two vertices. Each surviving edge comes from an old edge, whose overlap in that group was at most $w$. Join the group trees arbitrarily. Edges between groups have zero width. This proves the upper bound $`w+1`$ on the new optimum even if each group itself has many components.

The original interleaving works directly when each group's observation spaces are connected, meaning every proper nonempty cut within the group has positive rank. Every group straddling a given edge already pays at least one at that edge. Hence the same tree costs at most $`2w`$ after the private pins. Any $r$ further affine equations add at most $r$ to either bound. These are **existence** arguments for the tree search above. It suffices to receive the projected factors and remaining equations. The group labels and old chart can be absent.

For sharpness on a given tree, split each path $`ab,bc,cd`$ after its first product and impose $`d=a`$. The contribution at that edge rises from one to two. At six interleaved paths the peak width goes from six to twelve and grouping brings it to two. Omitting the middle edges gives disconnected groups. The same interleaving rises from zero to six and grouping brings it to one. With $t$ such groups the same cut gains $t$.

The chain in the [crossing comparison](new-affine-links-after-one-guard-coordinate-is-lost.md#many-links-need-no-separate-readout) pairs each product $`x_i(y_i+x_{i+1})`$ with $`y_i z`$. Balanced intervals have at most two boundary variables plus $z$. At 4, 8, 12 and 20 pairs the measured width falls from three to two at $`z=1`$. Adding the final test $`x_1=1`$ gives a verified primary word in every case.

There is no universal bound. Consider the dense block family in the [balanced-cut obstruction](new-affine-links-after-one-guard-coordinate-is-lost.md#every-balanced-cut-can-have-many-actual-states). Keep the active products $`y_i\cdot1`$ as separate sites from the primary pairs $`x_i u_i`$. On any tree take an edge balancing the primary pairs by giving just those leaves weight one. All the fooling-set words there have the same evaluations at every active unary site. Exchanging the two halves of different words still fails, regardless of the placement of those sites. Thus the keys at this cut must distinguish the same exponential number of words. This obstruction concerns this list of factors. One may still exploit the affine equations in a different representation.

## The received inputs

At `c7bae7e6b` the [paired replay](../experiments/keeping_the_given_pairs_on_restricted_signed_inputs.py) uses the [signed fixtures](../experiments/one_missing_flag_in_every_signed_guard_component.py) at `fb1c4354b`. For the larger fixture, keep the three path products in one subtree, and put the six products for each new set of private variables in their own subtree, including the product that becomes zero. Only the three directions $`a,h,d`$ of that generator can connect a complete such subtree to other complete subtrees of its original group. Inside a six-site subtree the overlap dimension is at most twelve. This gives a uniform constant even with an unbounded number of subtrees and groups, one private pin per group and the one global parity. At eight groups of four such sets, 224 variables after the pins, the actual width was four before and three after, with at most eight keys.

For the signed checks the encoder supplies the primary renaming and the affine change of input coordinates is known. The resulting products and affine rows were checked to span exactly the recovered equations. The second trial forgets the tree and shuffles the pairs. Both runs use the same products, and each positive checks every original clause.

| Clauses per signing | Supplied tree words | Acquired tree words | Acquired peak keys |
|---|---|---|---|
| 2,378 | 1011, 947 | 609, 545 | 72 |
| 2,546 | Both empty | Both empty | 18 |
| 27,782 | 2759751588, 2759751332 | 2435135158, 2435135414 | 192 |

The [direct checks](../experiments/verify_private_product_codes_by_direct_restriction.py) at `7c2849bc2` covered 1,080 small systems, including repeated, degenerate and contradictory factors. Direct enumeration gave 608 positive bases and 460 hits after up to three specified quadratics. All 7,238 measured cuts matched the rank formula. A test requiring both free coordinates outside the path returned word 57. The [acquisition checks](../experiments/checking_every_fixed_side_of_a_product_tree_split.py) at `c7bae7e6b` compared 19,656 constrained minima with exact subset enumeration and 445 width trials with optimal decompositions. On 14 sites a rejected width-two trial had balanced-cut lower bound eight. On 108 shuffled products over 112 bits, a bag at rank eight required a weighted split. A rank-two cut worked, the final tree had width eight and 256 peak keys, and the verified word was 13153337344.

Reproduce from `9836fffd5`. The fixed-matrix check covers 2,048 assignments and the odd parity check gives counts 0, 2, 2, 2. Lean 4.19 at trust zero reports `propext`, `Classical.choice` and `Quot.sound` for `SplittingPairedNormalSpaces.split`. The acquisition algorithm and its runtime use the arguments above.

```sh
python3 -B experiments/verify_private_product_codes_by_direct_restriction.py
python3 -B experiments/keeping_the_given_pairs_on_restricted_signed_inputs.py
python3 -B experiments/checking_every_fixed_side_of_a_product_tree_split.py
cd lean
lean --trust=0 -DwarningAsError=true SplittingPairedNormalSpaces.lean
```
