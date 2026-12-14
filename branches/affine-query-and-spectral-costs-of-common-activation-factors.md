# Even a whole parity per query on the common activation factors

On the [fixed public pair](reading-one-forced-bit-through-private-demand-blocks.md), some common **nonnegative slack** of every polynomial-size zero-face test for the forced trials requires linear adaptive parity depth on the maximal true assignments. Each query can include any number of assignment bits. The lower bound holds at every positive margin. In contrast, after fixing just one rejecting row, logarithmic depth suffices for a sum representation of its shifted count.

There is a separate conclusion for **lift coordinates**. Arbitrary affine combinations can use negative coefficients. Some coordinate in every polynomial-size selection of lifts has Fourier sparsity at least $`2^{\Omega(N^{3/4}/\sqrt{\log N})}`$ and thus parity depth at least $`\Omega(N^{3/4}/\sqrt{\log N})`$. A single parity of all $N$ names has degree $N$ and sparsity one, so the [degree bound](common-signs-after-exposing-the-planted-edges.md) alone would allow it.

## Query and output conventions

Use the [original fixed-charge placements](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input). There is one fixed trial at the queried public bit, $N$ further free names and a planted graph with $m$ edges. Each row places the edges by an injection. The parity requests at the fixed trial have odd total, and the sibling works. On the other side take the maximal activations of every assignment $x$ extending the fixed trial. Each forces precisely its own word. The count $`H_{\phi,x}`$ is the number of violated predicates, also the number of missed activated clauses.

Take a common representation, with no restrictions on the real coefficients except the signs displayed here.

```math
 H_{\phi,x}-\epsilon_\phi
     =\sum_{i=1}^r a_{\phi i}\,q_i(x),\qquad
     a_{\phi i}\ge0,\quad q_i(x)\ge0,\quad
     0\lt\epsilon_\phi\le1 .
```

A parity decision tree for $`q_i`$ receives the assignment bits of $x$. At each node it obtains their sum modulo two on a chosen subset, then follows the answer. A terminal prints the exact real value. Each function may have its own tree. Both the function and its tree must still be shared by every row that uses it. We count worst-case classical queries, with arbitrary nonuniform descriptions. We give a separate count for arbitrary sparse real functions.

These are properties of **functions of the true column index**. The decision algorithm on public activations sees no supplied assignment. On a maximal assignment column, each input bit can be read as the parity of four permissions on clauses with two additional names and a fixed sign on the desired bit. Exactly one of those four clauses is violated if that bit takes the indicated value. The converse simulation fails for one query. A single permission can be the product of three distinct free bits. Allowing arbitrary parities of clause permissions would therefore change this query model.

## A depth bound for nonnegative functions

Suppose each function has a parity tree of depth at most $Q$. With $`D=\lfloor m/256\rfloor`$ and $`d=\lfloor D/2\rfloor`$, we claim

```math
 r\,4^Q\left(\frac mN\right)^{d+1}\ge1 . \qquad (1)
```

We use the [moving-charge laws](tiny-shifts-on-the-planted-public-activation-rows.md#local-tests-and-conditioning) for sufficiently large graphs. On the $m$ role bits their functional $`\Lambda`$ satisfies each parity request locally. It gives nonnegative value to every nonnegative function depending on at most $D$ roles, and sends the shifted row to $`-\epsilon_\phi`$.

Fix a nonempty leaf. Its accepting set is an affine flat over the binary field. The Walsh support of its indicator is the span over that field of all path query masks, of size at most $`2^Q`$. This is the affine subspace calculation of [Girish, Tal and Wu, version 2, Section 4 and Fact 4.2](https://arxiv.org/pdf/2103.11604v2#page=14). Each path equation fixes the sign of its character. For any mask outside the span there exists a translation preserving the leaf and negating this character. This works with repeated queries, dependent answers and adaptive trees. Empty leaves can be dropped.

Let $S$ be the image of a uniformly random injection. Averaging over unplanted variables keeps exactly the characters supported in $S$. Importantly one must intersect the **span** with the coordinate subspace on $S$. Discarding individual queries that use outside bits first can lose a surviving parity. On eight bits, the full parity and the one omitting bit zero both disappear individually when bit seven is averaged away, but their sum fixes bit zero.

For any fixed mask of weight at least $`d+1`$, its probability of surviving is at most $`(m/N)^{d+1}`$ by sampling without replacement. There are at most $`r\,2^Q`$ leaves. If (1) failed, a single injection would leave only masks of weight at most $d$ at **every** leaf.

The surviving masks of each leaf form a subspace. Every position occurring anywhere is used by exactly half the subspace, since translating by a mask using it exchanges the two halves. Thus the support union has size at most $`2d\le D`$. This makes the averaged leaf indicator a genuine nonnegative function on at most $D$ roles. Its functional value is nonnegative. Weight by the nonnegative leaf outputs, then by the row coefficients. The negative value required on this same row gives the contradiction.

Take $`m=\Theta(N)`$ and $`m\le N/2`$ from the available graph sizes. Then $`\log_2 r+2Q=\Omega(N)`$. The proof more generally charges the sum of $`2^k`$ over **all** nonnegative affine indicator terms of codimension $k$ instead of $`r\,4^Q`$. A nonnegative exact average over at most $`2^b`$ trees per function costs at most $b$ further bits in (1). We have no analogous claim about unrestricted randomization, errors, or coherent queries.

For comparison, let the representation depend on the row. On this one graph, the parity of the failed requests in any vertex subset uses just one query, on its edge boundary, adjusted by a known constant. Repeated bisection finds one failed vertex using at most $`\lceil\log_2 v\rceil`$ queries for $v$ vertices. Give each vertex a function that repeats this search and pays one if that vertex fails and was not selected. One extra query suffices. These nonnegative functions sum to $`H_{\phi,x}-1`$. Add the constant $`1-\epsilon_\phi`$ for any smaller shift. The queried boundaries now depend on the given row. Pooling all those functions into a small common list is exactly the step ruled out by (1).

## Why sparsity alone needs another argument

The support of a general function is not closed under binary addition. Even a nonnegative polynomial of degree at most $D/2$ can have negative value under the local functional. We test this on a genuine public input. [Mande and Sanyal, version 1](https://arxiv.org/pdf/2008.00266v1#page=1) provide an upper bound of order the square root of Fourier sparsity for Boolean functions. We have arbitrary nonnegative real factors, and even that square-root conversion would lose the exponential sparsity conclusion below.

Take the incidence graph between the 15 edges of the complete graph on six points and its 15 perfect matchings. Each vertex has degree three. If $M$ is its incidence matrix, then

```math
 MM^\top=3I+A,\qquad A^2=3I-2A+3J ,
```

where $A$ joins disjoint pairs and $J$ is all ones. Each pair has six disjoint pairs. Two distinct disjoint pairs have one common disjoint pair, while intersecting pairs have three. On the centered space the eigenvalues of $A$ are among one and minus three. This gives second adjacency eigenvalue at most two for the bipartite graph. Every vertex set of size at most 15 has boundary at least half its size by the centered indicator. If deleting six edges left all components of size at most 15, their boundary sum would be at least 15 and at most 12. Hence more than half the vertices remain together. Subdivide an edge and take the new vertex as the root. Each deletion on the subdivided path can be charged to the old edge, so at least 16 old vertices still lie together, a strict majority of the new 31.

Thus the same moving-charge definition works with $D=6$. On this 46-edge graph plus the trial bit, $`H-1`$ for a fixed injection is nonnegative, and its 32 nonzero characters are the empty mask and the distinct stars of sizes two and three. Their maximum weight is $`D/2`$. Nevertheless $`\Lambda(H-1)=-1`$. The support union uses all 46 edges. This is also why expressing a nonnegative function as a **signed** combination of easy leaves needs a different estimate.

## An exponential spectral cost with no degree bound

Now let every factor have at most $`2^K`$ nonzero Fourier coefficients, of any degree. Use the [signed placements](common-signs-after-exposing-the-planted-edges.md) with the same simple bipartite cubic Ramanujan base. The fixed charges on twice the ambient names contain them by restriction to $`(x,-x)`$. Every character restricts to a signed character, so sparsity cannot increase. The following conditions exclude width $`r\le2^L`$.

```math
\begin{aligned}
 &m\ge 2^{19},\quad 1\le L\le\lfloor m/2^{18}\rfloor,\quad
 d=\lfloor m/512\rfloor,\quad K\ge d,\quad N\ge m,\\[0pt]
 &N\ge 2^{780} L K\max(m^{1/3},\sqrt L),\\[0pt]
 &2^{L+K}(m/N)^{d+1}\le1/4 .
\end{aligned} \qquad (2)
```

We run **two unconditional estimates on the same placement**.

1. By the last bound in (2), with probability at least three quarters no factor has any surviving character of weight greater than $d$ after averaging out the unused positions. At such a placement the degree cap also holds after any subsequent answers on planted positions. Equivalently, a conditional Fourier coefficient on a residual mask $T$ is a linear combination of original coefficients on $T$ enlarged only by already exposed positions, followed by normalization. For $`|T|\gt d`$ and $T$ inside the placement, all those coefficients vanish.
2. Without assuming this good event occurred, run the [conditional squared-weight path test](common-signs-after-exposing-the-planted-edges.md#first-choose-the-placement) with weights zero above $d$. The expectation is over a uniform injection with **no conditioning on success in step one**. At any prescribed positive prefix first restrict the original factor to the given answers and normalize to mean one on the remaining ambient positions. Fourier support cannot grow under restriction, since each original character goes to a signed character. Every coefficient has magnitude at most one by nonnegativity. Thus $`\|q\|_2^2\le2^K`$ by Parseval. For $`1\le t\le d`$ use Boolean hypercontractivity with $`\theta^2=t/K`$ and interpolate between the first two norms. This gives

```math
 \sum_{|T|=t}|\widehat q(T)|^2
 \le (K/t)^t\|q\|_2^{4\theta^2/(1+\theta^2)}
 \le (4K/t)^t .
```

For a prescribed next cut of size $t$ the conditional mean squared coefficient is therefore at most $`(8K/N)^t`$. This improves the required estimate with $K$ taking the role of the previous degree parameter **only in the weight bound**. The marked-component cut count, $`p=256L`$, pruning and charges are unchanged. The summed expected cost of paths reaching charge $L$ across all factors is at most

```math
 2^L\sum_{h\ge L}2^{-27h}\lt 1/4 .
```

Hence there is a placement where no factor has a surviving high character and the total path cost is below one. All degree cap hypotheses at terminal leaves now hold, including for zero signed cylinder mass. Use the [one common sign choice](common-signs-after-exposing-the-planted-edges.md#then-choose-the-same-signs-for-all-leaves) for the resulting trees. All factors have nonnegative translated value on that row, contradicting the positive shift. Unlike the affine-leaf proof we have charged the actual magnitudes of the surviving low coefficients.

For polynomial width choose $L$ a sufficiently large constant times $`\log_2 N`$. Choose a graph with

```math
 m=\Theta\!\left((N/\log^2 N)^{3/4}\right),\qquad
 K=\left\lfloor \frac{d+1}{4}\log_2(N/m)\right\rfloor .
```

The available sizes grow by a bounded factor. The leading constant in $m$ can be sufficiently small for the middle inequality in (2), since $`m^{1/3}\ge\sqrt L`$ eventually. The last inequality holds for large $N$ since $`L+2\le3(d+1)\log_2(N/m)/4`$. Thus some factor has log sparsity at least of order $`m\log N=\Theta(N^{3/4}/\sqrt{\log N})`$.

## Original slacks versus arbitrary coordinates

Consider a common polyhedron given by $s$ inequalities, any equations and a designated nonnegative affine slack for each clause, with activation imposing its zero face. The body answers the forced trials. Choose any feasible lift $`w(x)`$ for each maximal true column. We claim (1) applies to the **original inequality slacks**, even if a designated face uses a separate affine form and computing it from the original slacks might be expensive.

By the affine version of Farkas's lemma, each designated form on the body is a nonnegative combination of the original inequality slacks and a nonnegative constant. The constant vanishes because some maximal true assignment satisfies the designated clause, so that the zero face is attained. Every proper triple here has at least two free names. Thus activation is equivalent to requiring zero on the individual original slacks used with positive weight. An identically zero form may simply be omitted.

For each incidence of a clause $i$ and such an original slack $`f_j`$, add the inequality

```math
 f_j(w)\le M_j u_i,\qquad 0\le u_i\le1 ,
```

using $`M_j\ge1`$ at least the maximum on the finite list of chosen lifts. At those lifts set $`u_i=v_i(x)`$, the corresponding violation indicator. This works because a satisfied clause zeros every constituent slack. A rejecting mask cannot have zero total permission on its activated coordinates, so linear minimization gives a positive gap. The [same affine Farkas transfer](decision-faces-for-the-public-clause-activations.md#the-input-and-the-real-comparison) with any positive shift up to the smaller of one and the gap now uses at most $`s+sb+2b+1`$ nonnegative factors for $b$ clause slots. Evaluated on the chosen list they are original slacks, constants, violation bits and their complements, or

```math
 M_j v_i(x)-f_j(w(x)).
```

If each original slack can be computed by a parity tree of depth $Q$, each factor has depth at most $`Q+3`$, reading the literal bits for a violation with singleton queries. For polynomial $s$ and the public cubic number of slots, (1) forces $`Q=\Omega(N)`$. Singleton queries of all assignment bits suffice conversely with unlimited nonuniform storage. This prices reads of an exact function, without pricing a table implementation as a polynomial-time solver.

If the lift instead uses polynomially many scalar coordinates and each has Fourier sparsity at most $S$, all factors have sparsity at most $`\mathrm{poly}(N)(S+1)`$. Affine combinations use the union of supports and each violation uses at most eight characters. Equivalently one may bound the **joint support union** directly, without the polynomial coordinate count. Applying (2) gives the stated lower bound. A parity tree of depth $Q$ has at most $`4^Q`$ characters by the leaf expansion, yielding the corresponding lower bound on the depth of some coordinate. No nonnegative decomposition of a general affine combination of coordinates was assumed.

These results concern selections of true lifts for a common body. They leave general high-complexity selections, arbitrary preprocessing of the original input, and the main class question open. A solver that merely checks feasibility need never compute a selected slack as a function of an assignment.

## Verification

The [leaf and row routines](../experiments/affine_decisions_on_the_common_activation_factors.py) and [public replay](../experiments/check_parity_leaves_on_planted_trials.py) at `8c5d8447f` run three controls.

* Every rank-two span on six variables, all four consistent answers and every retained coordinate set give 166,656 marginals. Walsh transformation of the projected truth counts agrees with the full span intersection in each. Redundant incompatible answers are checked separately.
* At the subdivided four-vertex graph, four switched rows and all 128 maximal true words per row reproduce the count minus one by parity bisection. For each row the cost including the final predicate is three reads on 96 words and four on 32. The same maximal columns reproduce each bit by the four-permission reading.
* The 47-name sparse obstruction uses 124 activated clauses. The checker verifies the incidence and common-neighbor identities, the honest all-zero projection, its failed opposite, 304 word counts against the exact spectrum and the row-specific violated-vertex search. The universal wrong-branch judgment follows by the parity sum.

[Lean](../lean/SupportsOnRestrictedParityLeaves.lean) at `4a2452d0e` checks the halving calculation given coordinate-flipping permutations and derives the support union bound from the short masks. The probability and spectral arguments are mathematical, as are the cited earlier results. The clean signed archive passed

```sh
python3 -B experiments/check_parity_leaves_on_planted_trials.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SupportsOnRestrictedParityLeaves.lean)
```
