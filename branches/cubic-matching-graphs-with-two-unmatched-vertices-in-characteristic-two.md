# Cubic matching graphs with two unmatched vertices in characteristic two

**Result.** There are arbitrarily large connected simple cubic graphs on $N$ vertices with maximum matching size $`N/2-1`$ for which ordinary polynomial calculus over any field of characteristic two requires degree $`\Omega(N)`$ and size $`\exp(\Omega(N))`$ to refute the perfect matching equations. Size counts monomial occurrences. The graphs have bridges. This gives a positive answer to the existence question on even graphs in [Austrin and Risse, TheoretiCS, §6.3, p. 38](https://theoretics.episciences.org/9848/pdf#page=38). It concerns the cost of these refutations. Finding a maximum matching still takes polynomial time. No complexity class conclusion follows.

This is an independent check of the two-copy substitution in ticket `testing-ordinary-binary-polynomial-calculus-on-even-matching-graphs`. The additional steps use three permutations, split each vertex into an odd path and complete the graph to degree three. The paired attachment through an odd graph was also suggested by 9a1c. Here each attachment has its own new vertex so the two missing edges can come from the same old vertex.

## What must survive the substitution

Use the [polynomial calculus rules on p. 11](https://theoretics.episciences.org/9848/pdf#page=11) and the [indicator convention on p. 13](https://theoretics.episciences.org/9848/pdf#page=13) of Austrin and Risse. An edge variable $X$ satisfies $`X^2-X=0`$. For incident variables $`Y_1,\ldots,Y_d`$ the polynomial set to zero is the indicator of a violation. In characteristic two it is

```math
I_d(Y)=1-\sum_{i=1}^d Y_i\prod_{j\ne i}(1-Y_j)
=1+\sum_{\substack{S\subseteq [d]\\[0pt]|S|\text{ odd}}}\prod_{i\in S}Y_i.
```

Each nonempty squarefree monomial occurs once per index in it before collecting. Thus the cubic constraint includes the triple product. Its linear part with constant term would accept three chosen edges. Indeed on every connected even graph the parity equations alone have a solution. Process a spanning tree from the leaves upward, using the parent edge to make the current degree odd, with all other edges off. The root has odd degree by the even order and the handshaking identity.

## A source with both degrees bounded by three

Use [Mikša and Nordström, JACM 71 (2024), Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38), as in the [earlier degree comparison](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md). A graph functional pigeonhole instance has one Boolean variable per edge. Each pigeon imposes $`\prod_i(1+x_i)=0`$ on its incident variables. At either kind of vertex all distinct incident pairs have product zero. With left degree at most three and at least $`t/4`$ unique neighbors for each left set of size $`1\le t\le s`$, the refutation degree exceeds $`s/24`$.

Take three independent uniform permutations between two sets of size $`h=n+1`$. Delete one fixed right vertex and merge parallel edges. Each of the $n$ remaining holes has one to three neighbors. Each individual permutation still matches all holes. For a singleton pigeon to lack a neighbor all its edges must hit the deleted hole, with probability at most $`h^{-2}`$ after union over pigeons.

For a failing set of size $`t\ge 2`$, let $u$ count destinations hit once, with multiplicities still present and before deletion. At most one of these destinations disappears, and all others are unique neighbors after merging. Hence $`u\lt 1+t/4`$. If $a$ counts all distinct destinations before deletion, then $`2a\le 3t+u`$, giving $`a\le 15t/8`$. Put $`b=\lfloor 15t/8\rfloor`$. For $`t\le ch`$ with $c$ sufficiently small the union bound is

```math
\binom ht \binom hb
\left(\frac{\binom bt}{\binom ht}\right)^3
\le \binom ht \binom hb (b/h)^{3t}
\le \left[C(t/h)^{1/8}\right]^t.
```

The last step uses $`t\le b\le 15t/8`$ and the usual binomial upper bound. Choose $c$ to make the bracket at most one half. Each fixed summand tends to zero and the geometric tail is summable. Thus for all sufficiently large $h$ there are such graphs with $`s=\lfloor ch\rfloor`$. Fix one, with $m$ edges. This is an existence argument.

## Twin holes and the affine edge values

Make two disjoint copies and join only corresponding holes by a vertical edge. Call the graph $D$. It has $`4n+2`$ vertices and $`2m+n`$ edges. Each copy has too many pigeons to match them all. One permutation in each copy leaves exactly one pigeon unmatched. Components have even order since every source component has a hole and is joined to its twin. Reversing the bipartition in the second copy makes $D$ bipartite.

Send both copies of each horizontal edge to the same source variable. At each hole send the vertical edge to $`w=1+\sum_i x_i`$ using precisely its incident variables. Any affine sum of bits and a binary constant satisfies its Boolean equation by summing source Boolean equations.

At a pigeon the difference between $`I_d`$ and its source product consists of positive even degree monomials. Each contains a forbidden pair. At a hole the constant and linear contribution to $`I_{d+1}`$ cancels and each remaining term contains at least two distinct horizontal factors even before expanding $w$. Here $`d\le 3`$ counts horizontal edges, so even at arity four the maximum degree is three.

Two further facts hold at each vertex of $D$ for its list $y$ of substituted edge values.

1. The polynomial $`1+\sum_i y_i`$ is derivable in degree three. At a hole it vanishes identically. At a pigeon subtract all terms of degree at least two from the source product using the pair constraints.
2. Each $`y_i y_j`$ for $`i\ne j`$ is derivable in degree two. The only new case is $`x_i w=x_i+x_i^2+\sum_{j\ne i}x_i x_j`$.

## From the higher arities to a connected cubic graph

At a vertex of degree $d$ in $D$ list the ports in any order. Replace it by the path

```math
p_1,s_1,p_2,s_2,\ldots,s_{d-1},p_d .
```

Keep external edge $i$ at $`p_i`$. In a perfect matching the $`d-1`$ separators must consume different ports, leaving exactly one port matched externally. Conversely, deleting that one port leaves two even paths with unique perfect matchings. This also lifts the matching missing two vertices by leaving one port unmatched at each missed vertex. The path graph $P$ obtained this way has even order in each component. For its two edges at $`s_i`$ use

```math
Y_{p_i s_i}=\sum_{j\gt i} y_j,\qquad
Y_{s_i p_{i+1}}=\sum_{j\le i} y_j .
```

Each new vertex sees a partition of the original list into at most three groups. Pad missing entries with zero. For the three group sums the linear contribution with constant term is precisely the first fact above. Expand the product of the first two sums into distinct pairs, available by the second fact. Multiplying these by the affine third sum costs at most degree three.

Write a stub for each unit missing from degree three in $P$. The counts follow by summing the numbers of ports and separators and keeping all external edges.

```math
|V(P)|=8m-2,\qquad |E(P)|=10m-3n-4,\qquad
3|V(P)|-2|E(P)|=4m+6n+2.
```

Each component has an even number of stubs by parity, and each replacement path contributes at least two. Pair stubs to join the components cyclically using two from each component, then pair the rest internally. For each pair add two adjacent new vertices. Join each to its specified stub and to its own copy of a complete graph on four vertices with one edge subdivided, attaching at the subdivision vertex. This gives a connected simple cubic graph, including when both stubs belong to a single old vertex.

In any perfect matching the bridge into each five-vertex part is forced since a matching internal to that part cannot cover it. Give the bridge value one, both remaining edges of its outer endpoint zero and the four original vertices a constant perfect matching avoiding the subdivided edge. Give the remaining edges in that part value zero. Every added vertex satisfies its indicator identically. All earlier indicators see only extra zeros. There are twelve new vertices per pair, so the final counts are

```math
N=32m+36n+10,\qquad M=3N/2=48m+54n+15.
```

The forced edges preserve impossibility, and the constant choices extend the matching with two missed vertices. Even order proves its optimality. The intermediate bipartite graph $P$ already gives maximum degree three. This maximum degree is sharp. In a graph of maximum degree two without a perfect matching, an odd component exists and summing the linear indicators on it yields one.

## Degree first, then size on the target

Take any formal refutation of degree $`D_0`$ on the target. Substitute on every line. Linear combinations commute. At a multiplication by a variable the nonzero parent has degree at most $`D_0-1`$, since formal multiplication by a variable increases its degree by one. After substitution multiply the derived parent separately by each variable of the affine replacement and combine those lines with the appropriate multiple of the parent. Zero lines cost nothing. Together with the axiom derivations this gives a source refutation of degree at most $`\max(3,D_0)`$. Projecting formal polynomials modulo the Boolean equations can only decrease this cap. The argument permits cancellation and subsequent multiplication of a derived low-degree polynomial.

The source theorem forces linear degree since $`n+1\le m\le 3n`$. Apply the size–degree bound of [Impagliazzo, Pudlák and Sgall as stated in Mikša and Nordström, Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) to the final equations on $M$ variables. For minimum degree $`D_*`$ and axiom degree three this gives

```math
\mathrm{Size}\ \ge\ \exp\!\left(\Omega\!\left((D_*-3)^2/M\right)\right)
=\exp(\Omega(N)).
```

This is a size bound on the final graph. The cited theorem applies even with formal complement variables. For axioms in the original variables, replacing every complement by one minus its variable preserves the degree cap by the same multiplication argument. Thus the required degree is the same, and ordinary polynomial calculus is a subsystem. Counting monomials after expanding the affine substitution would give an uncontrolled comparison. Adding extension gates would also change the proof system.

## A local check over other fields

The same final graphs work over every field with the exact indicators. Use the [integer sign choice for twin loads](../experiments/check_integer_corner_residuals_of_the_twin_load.py) of 9a1c, with vertical value $`1-\sum_i x_i`$. Keep the path sums and attachment constants. Each final Boolean or vertex axiom pulls back to a polynomial of degree at most three on the edges of one source vertex, or to zero on the constant part. At a pigeon every singleton choice is legal. At a hole the legal choices are zero and the singletons. Each makes the list entering the path exactly one-hot. The group sums remain one-hot and every edge is Boolean.

Reduce the pulled-back polynomial formally by source Boolean equations and distinct-pair conflicts, multiplying only up to degree three. This leaves an affine polynomial vanishing on all the legal choices just listed. At a hole it is zero. At a pigeon it has the form $`c(1-\sum_i x_i)`$ for its constant coefficient $c$, by evaluation on each singleton. This is derivable at the same cap from $`c\prod_i(1-x_i)`$ by canceling terms containing distinct pairs. The proof therefore uses the same source theorem and size bound. The other-field extension here is algebraic. The literal graph replay and Lean check below use characteristic two.

## Controls and comparison

The [independent check](../experiments/cubic_regular_matching_from_the_twin_hole_loads.py) interpolates the indicator from all Boolean assignments through arity eleven, retaining powers in the substitution. Using the sum alone as the vertical value fails on each legal load. Reading another hole instead fails whenever their legal loads differ. At three horizontal edges the direct hole and pigeon residuals have nine and three terms. At ten they have 3,071 and 511. Every term contains a forbidden pair.

On the three successive graphs the checker verifies all substituted indicators, Boolean equations and maximum matching deficits. The final graphs of orders 110, 178, 374, 870 and 1,430 each miss exactly two vertices. The parity solution on the last graph violates 17 indicators. Both positive controls, of orders 136 and 396, have perfect matchings at every stage. These examples test the substitution independently of expansion.

[Lean 4.19 at trust zero](../lean/CubicMatchingPortSums.lean) checks the indicator expansion, the passage from pair products to the grouped cubic and the destination count. Its additive subgroup hypotheses require the pair derivations and multiplication rule explained above. The graph, probability and proof-size arguments are mathematical checks.

The initial comparison used even-order matching principles, onto functional pigeonholes, characteristic two, cubic graphs and degree–size tradeoffs. The first change was to test the literal indicator before any degree argument. The [sparse graph result in ECCC TR19-174, Theorem 5.4](https://eccc.weizmann.ac.il/report/2019/174/download/#page=20) concerns resolution. [Biswas and Nenadov, Theorem 1.1, version two](https://arxiv.org/pdf/2506.07700v2#page=3) treats odd order in the other characteristics. Searches of journal versions, ECCC and arXiv did not identify the same characteristic-two conclusion. Priority remains open.
