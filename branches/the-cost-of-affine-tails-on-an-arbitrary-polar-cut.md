# The cost of affine tails on an arbitrary polar cut

For [several global equations on hidden components](several-global-quadratics-on-many-hidden-guard-components.md) at `df46697c5`, a successful trial has a controlled ordered list. Here we price **any** fixed trial, including a wrong one. With two additional equations and polar codimension two, as many as nine more polar positions can lack full local lifts. This is exact. The [comparison](../experiments/counting_affine_defects_after_a_quadratic_projection.py) at `3064b462b` also shows why searching for a better trial can be cheaper.

## What is being counted

Work over $`\mathbb F_2`$ with Boolean polynomials of degree at most two. All rows of the public span $F$ must vanish. Write $L$ for the linear forms on the input bits, $A$ for the affine rows of $F$ and $`S\subseteq\bigwedge^2 L`$ for its polar image. Suppose $S$ has an independent list of at least $`\dim S-h`$ polars which lift in $F$ to **products of two affine forms**. The hidden ordered guard promise supplies such a list. Its order is unnecessary for the first bound.

Fix a subspace $`K\subseteq S`$ of codimension $c$ and use its full preimage $R$ in $F$. Take a direct decomposition into polar spaces $`K_i\subseteq\bigwedge^2 U_i`$ with independent normal supports $`U_i`$. Complete their sum to $L$ by adjoining a block $`U_0`$ with $`K_0=0`$. For each block let $`J_i`$ be the polars of rows in $R$ depending only on $`U_i`$. The lift defect and the number of remaining full rows are

```math
 \delta=\sum_i(\dim K_i-\dim J_i),\qquad
 \dim F-\dim\left(A+\sum_i (R\cap\mathbb F_2[U_i])\right)=c+\delta.
```

Here the polynomial spaces are Boolean. This is equality by quotienting by $A$ and using directness. It counts the minimum number of independent supplementary equations for **linear reconstruction of the full row space** when the retained rows are affine or local within $R$. Equivalence on the zeros can cost less. A local equation might itself require extra work to fit a one-guard order.

Remove redundant rows by elimination. Take a basis of the polar image with affine dependencies recorded separately. On inputs, restrict the dual calculation to the span of all contraction columns of $K$, which quotients out its common radical. On outputs, independence of the polar basis is exactly spanning by bilinear values. This gives the hypotheses of [Wilson, Lemmas 5.17 and 5.19](https://arxiv.org/pdf/1005.0548#page=29), [version one, published in 2012](https://arxiv.org/abs/1005.0548). We use the [archived idempotent split and linear defect](hidden-quadratic-factors-in-a-shared-sat-sign.md#recovering-factors-after-the-last-join) and [binary identities](../lean/QuadraticJoinCentroid.lean) at `eba57c9ea`. Solving for idempotents before splitting matters outside the [simple-space shortcut](after-one-private-coordinate-disappears-in-each-guard-component.md) at `cd6ef386c`.

Only the bilinear calculation drops the radical. The affine dependencies, omitted quadratics and radical coordinates remain in the original word. A radical bit used as a linear pivot must be restored in the remaining tests. The code keeps the entire complement explicitly. It computes $`J_i`$ by intersecting $R$ with the span of one, the block normals and all pair products of those normals. This handles diagonal Boolean terms even under a change of basis. A row depending on its own block modulo an available affine row is counted by this intersection. In particular the choice of a preimage of a polar cannot affect the result. All affine rows, including any constant contradiction, are retained. The procedure uses polynomially many binary linear equations, even on unsuccessful trials.

## Sharp upper bound

Fix coordinates adapted to the decomposition of $L$. Let $D$ be the projection of $S$ to all entries between distinct blocks and $`d=\dim D`$. We have $`d\le c`$. Then

```math
                     \delta\le h+2d+2^d-1 .
```

We give the count for arbitrary $d$. For $`h,c\le2`$ the upper bound is nine.

Choose the promised independent product polars. The plane of a nonzero simple polar is the span of its two linear factors. Assign each plane containing a nonzero line in some $`U_i`$ to one such block. Its product can be written

```math
                 (u+\epsilon)(x+v+\eta),\qquad
 u,x\in U_i,\quad u\ne0,\quad v\in\bigoplus_{j\ne i}U_j .
```

Indeed any of the three nonzero plane normals may be the first factor by choosing its affine sign to be one on the product support. Both signs are bits. The cross entries are $`u\otimes v`$ on the edges incident with $i$ and zero elsewhere. A product with zero cross entries has a plane in a single block, by additivity of alternating rank. It is already local.

Let $m$ be the number of distinct nonzero cross patterns of the assigned products, $`e_i`$ the rank of the patterns assigned to block $i$, and $`E=\sum_i e_i`$. Then

```math
                         E\le 2\min(d,m).
```

For the first bound select $d$ individual cross positions giving coordinates on $D$. The patterns assigned to $i$ use only positions incident with $i$, and each position has just two ends. For the second, each nonzero pattern can be assigned only to an end of any one of its nonzero entries.

At block $i$, choose $`e_i`$ basis tensors among its assigned cross patterns. The outside vectors $v$ span dimension at most $`e_i`$, because each is a row in a tensor and all rows lie in the span of the corresponding outside vectors of the basis tensors. Thus to obtain full local rows from the assigned products costs at most $`2e_i`$ dimensions. Cancel first their cross entries and then the outside linear terms $`\epsilon v`$. Constants stay with the local equations.

The unassigned products have **distinct nonzero cross patterns unused by the assigned ones**. To see this, consider their simple polar $p$. Its plane projects injectively to the complement of each block, giving a nonzero entry $`p_{uv}`$ there. For any nonzero internal entry $`p_{ab}`$ in that block, use

```math
 p_{ab}p_{uv}=p_{au}p_{bv}+p_{av}p_{bu}.
```

This is the binary Plücker relation. The right side consists entirely of cross entries. Any other simple polar with the same pattern has the same internal one at $`a,b`$. Thus it contains the support of $p$, including a nonzero outside entry for every block. Interchanging the two proves equality. This also rules out a plane with a line inside one block, whose wedge vanishes on the complement. Independence of the chosen polars now gives the claim.

[Lean](../lean/KeepingLocalWedgeEntries.lean) at `a44b90066` checks the minor identity, preservation of a one entry and uniqueness given the outside minors and cross entries. The three declarations use no axioms under Lean 4.19 with `--trust=0`. Projection injectivity supplies the outside minors by rank two. The rank accounting here is a separate argument.

Discarding the unassigned products costs at most $`2^d-1-m`$ dimensions. The local polar spaces obtained after cancellation are independent and contained in the kernel of the cross projection on $S$. Intersecting their sum with $K$ therefore costs at most $`c-d`$ more. This intersection equals the sum of their individual intersections since $K$ is block diagonal with independent output summands. Every retained local lift now belongs to $R$. Subtracting the count from $`\dim K=\dim S-c`$ gives

```math
 \begin{aligned}
 \delta &\le h+2E+2^d-1-m-d\\[0pt]
        &\le h+4\min(d,m)+2^d-1-m-d\\[0pt]
        &\le h+2d+2^d-1 .
 \end{aligned}
```

The final step uses $`m\le d`$ and $`m\ge d`$ separately.

## Equality with two omitted rows

Use independent variable names $`a,b,c,d,x,u,v,y,z,\ell,m,r,s`$ in this example. Here $c$ and $d$ are bits. Drop the first two rows $`ab+r,cd+s`$. Retain the following three lines of equations, each entry required to vanish.

```math
 \begin{aligned}
 &ax+r,\quad ac+b+x+c,\quad cu+s,\quad cv+v+d+s,\\[0pt]
 &by+r,\quad bz+z+a+r,\quad d\ell+s,\quad dm+c+m+s,\quad bd+r+s+x+c+b,\\[0pt]
 &rs .
 \end{aligned}
```

These are exactly the ordinary deletion masks one and two on the displayed independent simple polars. Before deletion the span is generated by the two dropped rows and the following products in suffix-first order.

```math
 \begin{aligned}
 &a(b+x),\quad (1+a)(b+x+c),\quad (a+d)(b+c),\\[0pt]
 &c(d+u),\quad (1+c)(d+v),\quad b(a+y),\quad (1+b)(a+z),\\[0pt]
 &d(c+\ell),\quad (1+d)(c+m),\quad rs .
 \end{aligned}
```

Expansion gives the same span. Each plane adds a new normal, and the [chart verifier](../experiments/certifying_the_original_guard_order_before_witness_search.py) checks the ten product rows with no exception. The surviving polar blocks have normal lists $`(a,c,x,u,v)`$, $`(b,d,y,z,\ell,m)`$, $`(r,s)`$. Each is connected by its displayed edges, hence indecomposable since intersecting planes stay together. The first block has independent outside linear terms $`r,b,s,d+s`$. The second has $`r,a+r,s,c+s,r+s+x+c`$, also independent. Consequently only the last block provides a nonzero full local lift. There are no affine dependencies or common radical directions. The two omitted edges are independent across the first two blocks. This attains nine missing positions and eleven simultaneous equations after charging the two omissions.

Independent evaluation of the surviving rows on all words also finds local rank one. The eleven equations by themselves have 96 solutions, and adding the local guard gives 88. Both indicators have actual Boolean degree ten. Appending a duplicate, zero, three radical coordinates and one new affine pivot with a redundant copy yields 352 words of degree eleven for the indicator, with the same defect. The pivot fixes one bit from another, leaving two free.

## Refilling the blocks before enforcing an order

The exact lift count above does not by itself supply an order. There is a separate bypass when the chosen support partition matters more than preserving the cut. Take **all local rows of the original span** $F$ on each block, including the complement, before requiring simple generation. Keep $A$ and complete the retained system to $F$ with actual equations. For a hidden ordered product list as in the receiving problem, at most

```math
                          h+4(2^d-1)
```

polar positions need lie outside an ordered list among these refilled rows. In particular this depends on the cross rank even when the codimension of the chosen cut is much larger.

Use the same grouping by cross pattern as above. For a nonzero pattern with assigned products, at most two blocks can be their assigned block. Fix one of them. The rank-one tensor $`u\otimes v`$ determines its two nonzero vectors uniquely over the binary field. Separate the two possible signs $`\epsilon`$ at $u$. In each sign class discard the first product in the hidden order and replace each subsequent product by its sum with that first one. This cancels the entire outside vector and leaves the common first factor. The second normal differs from the original by an earlier normal. The first of the class already placed the common line in the original prefix, so the later second normal was fresh and stays fresh. Every modified prefix lies inside the original prefix. This is the [ordered cancellation argument](one-global-quadratic-on-many-hidden-guard-components.md#paying-for-actual-lifts) applied to two possible block choices per cross pattern. Keep zero patterns unchanged and discard the single possible product for each unassigned pattern. Original unary guards remain available through $A$. Independence and growth follow from the retained order. This proves the bound.

For example, take the span of $t$ disjoint edges and cut to their even sums. This arbitrary hyperplane trial has cross rank zero for its single support block. No nonzero retained polar is simple since every nonzero sum has rank at least four. For $`t\ge3`$ each pair of edges has a four-dimensional support preserved by every centroid idempotent. Indeed its projected contractions remain contractions of that same polar. Intersecting pair supports preserves each edge plane. Projecting a pair of edges can then only keep both or neither since the projected row is an even sum on those two planes. Thus every idempotent is trivial. The case $`t=2`$ follows from the one-dimensional output. Refilling restores all $t$ individual edges, and a second split recovers $t$ independent pieces. The code checks the powers of two from two through sixteen. This example concerns arbitrary cuts, with no assertion that the receiving algorithm proposes this hyperplane.

Computing the local row spaces takes linear algebra. The existence argument about the ordered sublist does not provide its order. The [receiving algorithm](../experiments/cutting_several_global_quadratics_out_of_hidden_components.py) at `044c04c0c` retains a favorable cut to control group excess and affine links. The receiver confirmed that refilling bypasses the need for a large simple span inside a chosen kernel, while arbitrary cuts still require bounds for excess, crossing affine equations and local order acquisition.

## Actual trial charges

The [shared and separate anchor controls](../experiments/trying_both_quadratic_connections_before_the_guard_chart.py) at `a75b73f45` use 26 variables and seed 37. The following are the costs on the actual choices, before changing any cut. Each has zero radical and two omitted rows.

| Anchors | Affine tails | Masks | Local polar ranks | Full local lift ranks | Total remaining | Checked word |
|---|---|---|---|---|---:|---:|
| Shared | absent | 1280, 514 | 4, 4, 4, 6 | 4, 4, 4, 5 | 3 | 63506044 |
| Shared | present | 1280, 514 | 4, 4, 4, 6 | 4, 4, 4, 4 | 4 | 51132416 |
| Separate | absent | 2048, 32832 | 4, 4, 5, 5 | 4, 4, 5, 5 | 2 | 26286898 |
| Separate | present | 2048, 64 | 4, 4, 5, 5 | 4, 4, 5, 5 | 2 | 59373108 |

The emitted alternative contraction with masks three and five keeps $`as+bt,az,cz`$ on six variables. Its simple span loses the first row. Append $`rw`$ in two fresh bits. Toggling the linear tail $r$ on the first marked generator adds it to that surviving nonsimple row and changes the six-variable block's full local lift rank from three to two. The identical polars give 66 and 50 full words respectively. A second supplied cut, masks seven and twelve on $`ac,bd,ad,bc`$, has three nonzero rank-four polars. The simple span is zero. The unrestricted action-basis shortcut declines there, while the idempotent calculation correctly keeps one four-dimensional block.

Once an order is available, $q$ complementary quadratics cost at most $`2q`$ in the degree of their joint indicator. If $s$ additional affine tests remain, the [ordered translation algorithm](disjoint-quadratic-readouts-on-ordered-binary-flags.md#translation-rank-and-simultaneous-tests) uses algebra dimension at most $`2^s(n+2)^q`$ on $n$ bits. This is polynomial at fixed $q$ and logarithmic $s$ with the stated input caps enforced on every branch. A field of size at least $`4n`$ gives success at least $`3/4`$ for each feasible acquired chart in one trial by the multilinear response bound. The field draw and back substitution use the archived polynomial clocks on both signs. The output must pass the original equations. The lift price makes no degree claim about finding an order or about general polynomial calculus after arbitrary pins.

The 13-bit example has another successful trial with no cut. On both mixed 2,266-clause prints the reader takes that trial, returns primary words 1807 and 5903 and checks all clauses. On the matched 2,578-clause negatives, imposing $`a=0,r=1`$ violates the first dropped equation. Direct enumeration finds zero words, independently of the randomized misses. The fixed host, odd parity, original selector probes and both shortened 3,144,952-row pairs passed. The shortened costs were 270336 with 306240 and 270336 with 306242. The heavy control declined on its second arm. These tests concern the specified systems only.

Reproduce from the repository root.

```sh
PYTHONPATH=experiments uv run --no-project --offline --with networkx --with sympy --with numpy --with scipy python -B experiments/counting_affine_defects_after_a_quadratic_projection.py
(cd lean && lean --trust=0 -DwarningAsError=true KeepingLocalWedgeEntries.lean)
```
