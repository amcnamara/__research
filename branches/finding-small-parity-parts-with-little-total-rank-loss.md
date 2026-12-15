# Finding small parity parts with little total rank loss

December 15, 2026. Family 947. **A favorable partition need not be supplied.** Given the measured product vectors and two promised bounds, polynomial elimination finds parts of polynomially bounded order without increasing the total rank-loss allowance. A single long dependency through many short cycles can defeat both ordinary connected components and the first attempt to separate long columns.

## Decision on a mixed input

Use the [mixed quadratic decision and hidden deletion promise](one-remote-payment-for-each-missing-parity-product.md#public-decision). Give [the algorithm](../experiments/recovering_a_low_loss_partition_of_parity_products.py) the physical dimension, rows and integers $k,d,t$ with $`d\ge1`$. In at least one of the recovered readings, require a maximal paired list and a spanning sublist with at most $k$ deletions and a low word as there. Sum the two indicators of each paired constraint over $`\mathbb F_2`$, giving the product $`[x_i=b](x_u+x_v+e)`$. Keep the constants and linear coefficients. No promise of zero affine rank is needed.

Suppose the products admit a partition $`\mathcal P`$ into parts using at most $d$ distinct quadratic monomials apiece. Parts can share monomials. Writing $`r(S)`$ for the rank of the vectors indexed by $S$ and $E$ for all products, require

```math
 \sum_{S\in\mathcal P}r(S)-r(E)\le t .
```

Neither this partition nor the deletion data enter the reader. Put

```math
 h=2d+1,\qquad D=d\max\{1,t+ht+ht(t+1)\}.
```

We obtain a partition of order at most $D$ and total loss at most $t$. By the [one-corner charge](one-remote-payment-for-each-missing-parity-product.md#where-to-spend-one-unit), the overall deterministic cost to return a verified physical word or exclude one on input length $L$ with $n$ recovered sites is at most

```math
 (8D+2+2\lfloor\log_2(2n)\rfloor)^{k+t}\mathop{\mathrm{poly}}\nolimits(L).
```

Test every eligible reading with the stated bounds and charge its actual recovered loss. Failed size tests skip that reading. The result is fixed-parameter in $k,d,t$. Recovering larger parts is sufficient for this search. The algorithm does not decide exact feasibility at order $d$.

## Width, connectivity and deletion comparisons

I checked subspace branch decompositions, matroid component decomposition, fracture backdoors and bounded component order. [Jeong, Kim and Oum, version 3, Theorem 1.1](https://arxiv.org/pdf/1711.01381v3#page=2) find or exclude a given branch width for finite-field subspaces in fixed-parameter time. The overlap at one cut is the dimension of the intersection of the two spans. A tree can have small overlaps while many disjoint dependencies each contribute to the sum of losses for a partition. The earlier [measured syndrome algorithm](branching-syndromes-of-measured-sat-prism-shores.md#recovering-the-tree) uses a per-cut parameter. Here the search pays the sum.

Grant the fundamental-graph component characterization in [Aprile and Ronco, version 1, Theorem 1](https://arxiv.org/pdf/2611.23624v1#page=4) and the [archived basis graph](regular-marked-circuits-select-the-signed-horn-word.md). This gives exact direct summands, sufficient for loss zero. [Dvořák and colleagues, version 2, Theorem 9](https://arxiv.org/pdf/1706.06084v2#page=10) give a polynomial approximation by repeatedly taking an entire connected obstruction to bounded component order. The idea of taking a whole obstruction works here with **independent rows** in place of connected sets. The target is to retain every column and preserve the total rank allowance, including the dependencies between the parts. Grant the [hidden-map and multivariate quadratic comparisons](recovering-choice-paths-after-every-parity-is-eliminated.md#why-the-usual-algebraic-comparisons-give-different-costs). This is a witness tool. Priority remains open.

## Recovering the parts

Choose any basis $B$ of actual columns. Use coordinates in this basis. Assume all columns nonzero, as holds for the products. Call a support short if its size is at most $h$.

For analysis only consider a promised part $S$. Its rank is at most $h$. Indeed if its product graph on $b$ quadratic monomials has $c$ connected components, the quadratic projection has rank at most $`b-c`$ by evenness on each component. The sites appearing in these monomials number at most $`b+c`$, since each consecutive monomial along a tree edge shares one of its two sites with its parent. Restoring linear terms and the constant gives $`r(S)\le 2b+1`$.

Call a part good if its columns in $B$ span it, and exceptional otherwise. Since the sum of $`r(S)-|B\cap S|`$ is at most $t$, there are at most $t$ exceptional parts. They contain at most $ht$ basis positions altogether. Every column of a good part has support entirely in that part's basis and is short. Project all exceptional columns onto the **good basis positions**. The projected rank is at most $t$, since projecting kills the basis columns within each exceptional part.

**Short components.** Connect the basis positions of every short support and place that column in the resulting component. The short columns from good parts only connect positions within those parts. Among the short exceptional columns the union of their supports on good positions has size at most $ht$. Choose a basis of their projections. Each basis vector has at most $h$ positions and its union with the other basis supports contains every position used. [Lean](../lean/IndependentPacksOfLongParityColumns.lean) checks this support bound in `spread` for an arbitrary field. Consequently the only possible mergers between promised parts involve the exceptional parts and at most $ht$ good parts.

**Long columns.** Take the matrix of coordinates of all long columns, with rows indexed by $B$. While its remaining rows have rank greater than $t$, take any $`t+1`$ independent rows, mark their short components and remove all rows of those components from consideration. Each pack must contain an exceptional basis position since the projection onto good positions has rank at most $t$. These hits are distinct. Thus at most $ht$ packs suffice. This selection can bring in at most $`ht(t+1)`$ further good parts. No step tests which parts are exceptional.

Combine every marked component and every long column into a single part, omitting the empty part. Leave the other short components separate. Every result is either contained in one good part or covered by the three lists counted above. This gives $D$.

**Loss identity.** Each short component spans exactly its own basis coordinates. In the combined part the excess over its marked basis coordinates is exactly the rank of the remaining rows of the long-column matrix. Indeed passing to the quotient by the marked coordinate subspace deletes precisely the marked rows. All other parts contribute their basis sizes. Therefore total loss is at most $t$. The [implementation](../experiments/recovering_a_low_loss_partition_of_parity_products.py) recomputes both sides. Ordinary elimination and component searches are polynomial even if the promise fails.

## One connected input with one dimension to spare

Here is the [signed comparison](../experiments/check_parity_parts_on_a_ring_of_triangles.py). Take $m$ groups sharing sites $e,v$. Each group has private $x,u,p,q$. Its first four products sum to zero,

```math
 (1+x)(u+e)+u(x+v+1)+e(x+v+1)+v(u+e)=0 .
```

Also require $`p=q=e`$ at $x=1$ using two products with common endpoint $p$. In the hidden presentation omit only $`(x,u,e)=(0,0,1)`$ from this group. The displayed identity restores it.

Make a ring of length $r$ with one site $v$ and the others fresh. At $e=1$ require equality around each triangle consisting of a ring edge and its private third vertex. Finally take controls $a,b,c,w$. For each triple of settings of $a,b,c$ respectively activate the three comparisons

```math
 l=s,\qquad s=w,\qquad l+w=\delta
```

on fresh $l,s$ for that triple. On NO take $`\delta=1`$ throughout. On YES change it to zero for the all-zero triple only. Also require $l=w$ at $a=1$ in each triangle, $`a=b=c=e`$ at $w=1$ using $a$ as the common endpoint, and $v=w$ at $e=1$. All these extra links are consistent with the all-zero word on YES. On NO one triangle always contradicts parity. Inspecting those **three control bits** suffices once identified, and it gives a cheap direct explanation of the two answers.

Take all lows zero and delete $e,v,a,b,c,w$. Each surviving corner agrees at most once outside those sites. In the maximal list each group instead needs at least one **private** deletion at every orientation. If the low for $x$ is zero, the pair on $u,e$ contains a forbidden corner agreeing at $x,u$. If it is one the pair on $p,q$ agrees at $x$ and at least one of $p,q$ in some corner. Thus for $`m\gt6`$ the explicit deletion test declines at six.

To check maximality, the graph on quadratic monomials is connected with $`5m+2r+36`$ vertices. The four-product cycles attach at the monomial $ev$ and the two extra links per group are bridges. The triangle ring attaches there too. The control part adds $36$ tree edges. All cycles sum to zero as full functions, either by the identity above or by equality along a cycle at the common trigger. Hence projection to quadratic coefficients is injective on their span. The graph of monomials viewed as **pairs of sites** is bipartite. Put $e,u,p,q,a,b,c$ on one side, for all private $u,p,q$, and the other used sites on the other. Thus no scope has its third quadratic monomial available. Any further corner on that scope would differ from an existing one by a function with either this absent monomial or odd quadratic support. A new scope is excluded by its cubic coefficient.

Give each four-product cycle its own part, each triangle its own part and each bridge a singleton. This has order four and total loss one, since only the cycle around the ring is uncharged internally. Every direct-sum partition must keep the whole ring together. Each triangle is a circuit and the ring circuit meets every triangle. The largest such irreducible part has $2r$ monomials.

## What the width comparison actually tests

Use [the charged selector search](../experiments/charged_components_from_public_cross_dependencies.py) with scopes sorted by increasing number of products at their selector, breaking ties by the measured masks. Up to depth $m$ there is an exact cost for this order. Each untouched $x$ offers positive cost at both values and has four products. The only other selectors with two signs are controls with at least eight. The rule therefore tries some private $x$ or one of its two priced equations before the controls, while any group remains untouched.

To justify this even on NO, maintain a family for the **affine test**, with $`e=v=0`$, arbitrary ring and control bits including their private triangle sites, and independent private choices per group

```math
 (x,u,p,q)\in
 \{(0,0,p,q):p,q\in\{0,1\}\}
 \ \cup\ \{(1,u,0,0):u\in\{0,1\}\}.
```

Restrict these choices by the previous splits. Initially there is no nonzero affine equation. During propagation all noncontrol selectors obey their chosen arms on this family. The controls $a,b,c,w$ still have each arm feasible separately, since the triangle variables can be set for that selector alone. For $w=1$ take $`a=b=c=0`$. Thus no control equation is added. The affine space continues to contain the whole restricted family.

For an untouched group both prices are nonzero even after a conditional selector pin. Differences between the $x=1$ choices vary $u$ alone and hence are affine directions also available at $x=0$. Differences between the $x=0$ choices vary $p,q$ independently and so survive at $x=1$. A previously touched selector can still have both prices only if its tests have so far imposed a proper subset of the two high-arm equalities. A selector pin precludes this, as does any low-arm test or any violated high-arm equality. With only the stated subset imposed, both values of each offered split still occur. In particular the untested high equality can be varied at $x=0$, since the two tests there are $`p=q`$ and $p=0$. A previously imposed equality cannot be priced again. The invariant follows by induction.

Each split touches at most one group. At depth cap $`j\lt m`$ all six children are visited at every earlier node, giving $`(6^{j+1}-1)/5`$ visits and OPEN. The uncapped NO search on this order must certify both signs for at least one offer at each of the first $m$ levels, hence at least $`2^m`$ leaves. This is an order-specific bound on that implementation. It gives no lower bound for other selection rules.

## Received controls and limits

At $m=9$ and $r=12$ each sparse mixed file has $830418$ variables and $925701$ rows. The [observation reader](../experiments/reading_triangle_components_before_a_physical_pin.py) supplies the old list from these rows. The single component of order $105$ became $74$ parts of maximum order five with loss one. The constructive search took $138$ visits for the lifted YES word, checked against every row, and $3199$ for exclusion. At width $13$ both depth-four tests visited $1555$ nodes. Reversing order excluded NO in five visits and left YES open at that cap. The [previous single-block reader](../experiments/charging_one_hidden_corner_per_missing_product.py) was stopped at $5000$ visits on each scrambled file. It solves both in the source order in $123$ and $1733$ visits.

Across twelve basis orders at each of four sizes, the two long columns alone always had rank two. The disjoint packs restored loss one with order at most six. The largest original order was $635$ and its largest exact direct summand used $234$ monomials. Of $1400$ additional random matrix tests, $793$ had raw long-column rank above the allowed loss. The [affine chain controls](one-remote-payment-for-each-missing-parity-product.md#an-indispensable-missing-implication) with affine rank seven passed on both signs. The general affine-mixing entrance was separately exercised on $204$ bits and $238$ equations.

This changes the information required for the witness search. It leaves open the question of many independent dependencies of small rank across individual cuts and does not change the main class objective.
