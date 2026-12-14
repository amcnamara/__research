# Placing a forced trial after reading parities of the actual clause permissions

For a common list of nonnegative functions that represents the shifted losses on the [public trials](reading-one-forced-bit-through-private-demand-blocks.md), allow **any parity of the numbered clause permissions** in one adaptive query. On maximal true columns, every such query is a binary polynomial of degree at most three. We prove a tradeoff between adaptive depth and the dimension of the nonlinear part of all the queries together. The bound works for arbitrarily small positive shifts.

## What the functions receive

Fix one trial bit. Write $N$ for the number of other names and $x$ for their Boolean assignment. A maximal true column activates all proper signed triples satisfied by this word, including the pinned bit. Its permission $`v_c(x)`$ at clause $c$ is one exactly when every literal of $c$ fails. This gives the product of three binary affine terms, with a pinned term evaluated first. Changing from permissions to activations adds a known constant to each parity. Conversely, a product of one, two or three distinct variables is a parity of four, two or one permissions, respectively. Use their negative literals and sum over both signs on each distinct extra name completing the triple. On a hit, exactly one completion fails. As constants can be handled locally, every binary cubic query is available.

Use the [planted forced choices](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input). All placements of each permitted graph size are available among the activation masks. A graph edge occupies one free name. Each vertex parity request uses four clauses, with the fixed trial at the subdivision vertex. The odd total rules out that trial, and the sibling accepts the all-zero edge word. The score $`H_{\phi,x}`$ at placement $`\phi`$ is both the number of failed requests and the sum of permissions over that row's active clauses. A body used on arbitrary public inputs must work on all these rows and all maximal true columns. The input to that decision is still the activation and pin data. The following question concerns evaluating functions on the maximal true columns, where a query sees only its chosen parity of the permissions.

Suppose

```math
 H_{\phi,x}-\epsilon_\phi=\sum_{i=1}^r a_{\phi i}q_i(x),\qquad
 0\lt\epsilon_\phi\le1,\qquad a_{\phi i}\ge0,\quad q_i(x)\ge0.
```

Each $`q_i`$ has its own exact classical decision tree of depth at most $Q$, with arbitrary real outputs. The functions and trees are shared across rows. Take **every** probe appearing anywhere in **any** tree. In the square-free polynomial algebra over $`\mathbb F_2`$, let $`P_j`$ be the space of functions of degree at most $j$ and $V$ the span of the probes and $`P_1`$. Define

```math
 a=\dim((V\cap P_2)/P_1),\qquad b=\dim(V/(V\cap P_2)),\qquad
 W=1+\log_2(r+1)+Q .
```

Eliminate cubic terms first. A quadratic obtained by cancelling two cubic probes can contribute to $a$ even if every printed probe is cubic. The claim is

```math
 N=O\!\left((a+1)W+bW^2\right). \qquad (1)
```

This counts dimensions shared across all paths, including different factors. A bound on the dimension sampled along one path would give different information.

## The common restriction

Search terms included simultaneous affine restrictions, normality of Boolean polynomials, polynomial decision trees and linear subspaces of low-degree forms. [Cohen and Tal, Theorem 3.5 and Appendix B](https://arxiv.org/pdf/1404.0654#page=18) give simultaneous **constant** restrictions through any prescribed point and the binary derivative argument. For $t$ polynomials of degree at most $`d\ge 2`$ the dimension guarantee is $`\Omega((N/t)^{1/(d-1)})`$. We grant this comparison, including their derivative method. It already gives the asymptotic dimension needed for (1) when its mixed-degree estimate is applied to representatives after removing affine terms. Requiring constancy of the original query list can lose every direction. We keep linear readings, give the explicit binary cost and show where to put the physical clauses after this choice. Priority for the general restriction method is not claimed.

Fix any origin $o$. Some linear space $U$ of dimension $k$ makes all readings affine on $`o+U`$ and satisfies

```math
 N\le (a+1)k+b\left(2k+\binom{k}{2}\right). \qquad (2)
```

Start with dimension zero. Given directions $`u_1,\ldots,u_k`$, choose a direct complement to their span. A direction $v$ from this complement extends the affine readings exactly if each difference $`\Delta_v f(x)=f(x+v)+f(x)`$ is constant on the old flat. Its constant gives the new slope and may be one. By linearity it suffices to test $a$ quadratic and $b$ cubic representatives.

On the old flat the difference has degree at most two. Its singleton and pair coefficients in the old parameters are

```math
 \Delta_v\Delta_{u_i}f(o),\qquad
 \Delta_v\Delta_{u_i}\Delta_{u_j}f(o)\quad(i\lt j).
```

These must vanish. For a quadratic the first tests are linear in $v$ and the second vanish identically. For a cubic the first have degree at most two in $v$ and the second are linear. Indeed, each difference in a fixed old direction reduces degree by at least one, and the final difference at $o$ removes the constant in $v$. Every condition holds at zero.

There are at most $`\ell=ak+b\binom{k}{2}`$ linear and $`q=bk`$ quadratic conditions in $`N-k`$ variables. The product of one plus each condition is the indicator of a successful extension test. If $`\ell+2q\lt N-k`$, every monomial of that indicator misses some variable, hence its sum over the complement is even. Since zero succeeds, some nonzero direction succeeds. Iterating proves (2).

### A constructive bound with a different dependence on the cubic dimension

For **explicit** probe lists the reader in [the implementation](../experiments/shared_nonlinear_queries_on_maximal_activations.py) takes polynomial time in $N$ and their total description length to obtain

```math
 N\le(a+1)k+b\binom{k}{2}+bk(bk+1). \qquad (3)
```

At each step solve the linear equations first, leaving dimension $`n'\ge N-k-\ell`$. Each of the remaining polynomials $g$ has degree at most two and $`g(0)=0`$. To make all $q$ of them linear on the same subspace, pick one direction $u$, take a complement to it within the remaining candidates, and impose on future directions $v$ the $q$ linear equations

```math
 g(u+v)+g(u)+g(v)=0 .
```

The left sides are bilinear in the two directions. Thus there are no mixed terms on the chosen span. At most $`q+1`$ dimensions are spent per chosen direction. If $`n'\gt q(q+1)`$, at least $`q+1`$ directions can be chosen. The $q$ remaining linear readings then vanish together at some nonzero vector. This proves (3) at termination. All evaluations use square-free monomials of size at most three, and the successive kernels use binary elimination. The supplied tree descriptions can themselves be exponential. For the stronger (2) the small replay exhausts the residual kernel when needed, which can take exponential time. Neither algorithm promises to maximize the final dimension.

## Placing the real trial

Row reduce the basis of $U$ to identity on $k$ **original free names**. Parametrize $`o+U`$ by the values $z$ at those positions, absorbing the pivot part of $o$ into the change of parameters. Every $`z\in\mathbb F_2^k`$ occurs once. The remaining coordinates are affine functions of $z$. Every query at every node, including those reached after earlier replies, now costs at most one parity of $z$ with a known offset.

Use the original false rows that place their edges **only on these pivot names**. Row choice is possible because the common representation was required for every placement in advance. The restrictions of the true columns retain all assignments to the pivots. The false scores depend only on these assignments, so the same coefficients and shifts give a common representation of the smaller planted matrix. Placing on the first $k$ names without checking their projections need not preserve the score.

For sufficiently large $k$, take an available edge count $`m=\Theta(k)`$ with $`m\le k/2`$. The [assignment-parity bound](affine-query-and-spectral-costs-of-common-activation-factors.md#a-depth-bound-for-nonnegative-functions) then gives

```math
 1\le r\,4^Q(m/k)^{1+\lfloor m/512\rfloor}.
```

It follows that $`k=O(W)`$, including bounded $k$. Substitution in (2) proves (1). The proof needs only existence of the restriction. It never hands a hidden assignment or a restriction to the solver.

### Common polyhedra and the limit of the inference

Consider one polyhedron of $s$ inequalities and any equations, with activation imposing a designated zero face per clause. Assume correctness on the forced trials. Choose any feasible lift $`w(x)`$ of each maximal true column. If **each original inequality slack** evaluated at $`w(x)`$ has a permission-parity tree of depth at most $Q$, measure $a$ and $b$ on those trees.

The [original-slack reduction](affine-query-and-spectral-costs-of-common-activation-factors.md#original-slacks-versus-arbitrary-coordinates) splits each designated affine slack by Farkas's lemma. For $`B=8\binom{N+1}{3}`$ clause slots it gives $`r\le s+sB+2B+1`$ nonnegative terms with a positive shift for every false row. Besides constants, the slacks $`f_j(w(x))`$, violation bits and complements, there can be terms

```math
 M_j v_c(x)-f_j(w(x))
```

for constituent incidences, with $`M_j`$ bounding the slack on the finite selected list. Compute $`v_c`$ from at most three separate singleton readings using the four-permission identity. These additional queries are affine and leave $a$ and $b$ unchanged, even when the violation itself is cubic. Thus (1) holds with $`W=1+Q+\log_2(s+1)+\log_2(N+1)`$ up to a constant factor. No lower bound on the positive separation margin was used.

In particular, polynomial size and logarithmic depth require

```math
 \max\{a\log N,\ b\log^2 N\}=\Omega(N).
```

For quadratic probes only, $`Q+\log(N+1)=\Omega(N/(1+a))`$ at polynomial size. When $`a=0`$ and $`b\ge1`$, the corresponding lower bound is $`\Omega(\sqrt{N/b})`$. Counting arbitrary lift coordinates individually would require handling signed combinations. Also, a decision algorithm might never evaluate any selected lifts. This is a limitation on common representations and exact classical access to their functions. The unrestricted first choice, noisy or coherent access and both class objectives are open.

## Numbered checks

The [public replay](../experiments/check_clause_queries_on_free_placement_positions.py) at `2472560ca` uses 15 names, one pin and 3,640 proper signed slots. On each of the two pin values, literal evaluation of every slot on all 16,384 assignments agrees with its binary polynomial. For seven successive pairs of free bits $`A_i,B_i`$, use cyclic indices and form

```math
 R=\sum_i A_i B_i,\qquad C=\sum_i A_i B_i(A_{i+1}+B_{i+1}).
```

Each uses 14 numbered permissions. For $R$ take both signs of the pinned name. Use the sixteen readings $C$, $`C+R`$ and $`C+R+x_j`$ for all fourteen free bits. The last fourteen masks also include a clause satisfied by the pin to test the odd-mask activation offset. All probes are cubic. Their quotient has $`a=b=1`$. A common constant restriction would fix all the bits by subtraction. The sign of $R$ by itself has full Walsh support with every unnormalized magnitude 128.

A maximum common **affine** restriction has dimension seven. The polar form of $R$ pairs the two halves nonsingularly. Any direction space on which $R$ becomes affine is contained in its own perpendicular and hence has dimension at most seven. Equality holds for $`B_i=A_i+e_i`$ with any fixed $e$. There

```math
 R=\sum_i(1+e_i)A_i,\qquad C=\sum_i(1+e_i)e_{i+1}A_i .
```

Each maximal true mask in the next test has 455 permissions. We decode the true trial, check its public projection, compare each parity in both conventions and branch from the first answer to one of two different probes. We plant the seven-edge subdivision of the complete four-vertex graph on the $A$ names. The sibling passes with zero free bits. All 768 scores agree across the two pins, three offsets and 128 words. Using consecutive addresses 2 through 8 still rejects the fixed trial. It changes the score on the following counts per sign.

| Offset as a little-endian integer | Distinct pairs of readings for the two forms | Adaptive path sizes | Incorrect scores with consecutive addresses |
|---:|---:|---|---:|
| 0 | 2 | 64, 64 | 66 |
| 37 | 4 | 32, 32, 32, 32 | 58 |
| 127 | 1 | 64, 64 | 78 |

On the same offsets the polynomial and exhaustive one-step procedures gave dimension pairs $`(7,7),(6,6),(6,7)`$, respectively. All six generated seven-dimensional charts across the two pins preserve another 768 projected scores. One chart ends at free position 13 in zero-based indexing. This replay uses the public numbered projection. No production-size expanded matrices were built.

Across 90 further tests with 6, 9 or 12 variables, the polynomial procedure ended with smaller, equal or larger dimension than the exhaustive one-step procedure in 13, 76 and one case respectively. A different early choice can help later. Two cyclic controls had dimensions 12 of 24 and 24 of 48. For all 36 quadratic pair products on nine variables, the maximum common affine dimension is one since any two pivot positions would retain their product. Each product separately costs only two singleton readings. High shared dimension alone cannot certify hard individual functions.

[Lean](../lean/SharedNonlinearActivationParity.lean) at `5c0e63f5a` checks that singleton and pair tests suffice for a quadratic derivative, and that a constant derivative extends an affine reading with its new slope. The degree calculation, construction and lower bound above are mathematical. Both declarations passed at trust zero using `propext` and `Quot.sound`. The clean signed archive passed

```sh
python3 -B experiments/check_clause_queries_on_free_placement_positions.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SharedNonlinearActivationParity.lean)
```
