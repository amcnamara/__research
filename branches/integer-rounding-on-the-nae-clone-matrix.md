# Integer rounding and large minors on the signed NAE lift

The ternary signed NAE matrix gives an exact minimum-loss word algorithm when a small collection of integer linear forms makes its linear relaxation integral. On the dense high-girth lift at sufficiently accurate fixed parameters, every signing has a square minor of exponential magnitude. It can be found in polynomial time and certifies that the printed matrix is at **linear rank distance** from every totally unimodular matrix. This holds even after a small constant fraction of its rows is omitted. The clone projection gives a different place to apply the word algorithm.

## Recovering a word by linear programming on integer slices

Let $B$ have the signed literal coefficients in its rows, and use $`s=2y-\mathbf1`$ with $`y\in\{0,1\}^n`$. Row $c$ passes exactly when

```math
l_c\le (By)_c\le u_c,\qquad l_c=((B\mathbf1)_c-1)/2,\quad u_c=l_c+1.
```

Both endpoints are integers. On a bit word the distance to this interval is exactly the violation indicator, since $`(Bs)_c\in\{-3,-1,1,3\}`$. Minimize the sum of the two nonnegative slacks in $`By\le u+r^+`$ and $`-By\le-l+r^-`$ with $`0\le y\le1`$. A totally unimodular (TU) $B$ gives integral vertices, since negated rows, variable bounds and the two sets of unit slack columns preserve total unimodularity. The half-vector is feasible with zero slacks, so this case recovers a perfect original word.

More generally take an integer decomposition $B=S+UW$ for which the matrix obtained by stacking $S$ above $W$ is TU. For each possible integer $z=Wy$, impose $Wy=z$ and use $Sy+Uz$ in the two slab inequalities. Every slice is an integral polyhedron by the same argument. Minimize the linear objective and take an optimal vertex on each nonempty slice. The best word is an exact minimizer of the original integer loss, also for nonnegative integer row weights. The number of slice trials is at most $`\prod_j(1+|\mathop{\mathrm{supp}}\nolimits W_j|)`$, since the entries of $W$ are $`0,\pm1`$. Thus a supplied decomposition with polynomial product gives a deterministic polynomial algorithm. This includes fixed row count for $W$, or logarithmically many bounded-support forms. Fixed-size sets of sites whose deletion leaves a TU matrix can also be found by enumerating the deleted columns. A supplied normalized $`W=[I\ W_2]`$ suffices without supplying $S,U$: writing $`B=[B_1\ B_2]`$, test total unimodularity of the stack of $`B_2-B_1W_2`$ above $`W_2`$, then use $`U=B_1`$ and $`S=[0\ B_2-B_1W_2]`$. These are applications of the affine TU decomposition of Bader et al. [Affine TU reformulations and the prescribed-form test, Theorems 2 and 16](https://arxiv.org/abs/1508.02940)

A supplied signed identification $`s_i=t_i w_{f(i)}`$ can be used first. Add the coefficients of literals on the same quotient site, with the indicated signs. The row sum remains odd, and its value on a sign word remains in $`\{-3,-1,1,3\}`$ even when two sites merge. The same slack objective therefore gives the exact restricted optimum. Lift its minimizing word and check the original loss directly. For the [equal-size clone construction](high-girth-near-parity-gap.md#growing-girth), identifying a whole fiber and combining identical occurrence copies gives the original weighted base problem. A perfect base solution extends exactly; a word on the unrestricted lift can have different site values in one fiber. The base decomposition and the choice of any other identification are hypotheses of their respective algorithms.

## How much of a clone word suffices to recover the base

There is a sharp partial decoding rule on this same lift. For a proposed clone word, let $`p_1,p_2,p_3`$ be the signed literal probabilities obtained by sampling a uniform clone in each of the three fibers of a base occurrence. Independent sampling gives monochromatic probability $`F=p_1p_2p_3+(1-p_1)(1-p_2)(1-p_3)`$. If the actual failure fraction of that batch is $`v_c`$, the two box estimates give $`F\le v_c+2\delta`$.

For $`0\lt a\le1/2`$, if all $`p_i\ge a`$, then $`F\ge a^2`$. Check the corners of $`[a,1]^3`$ by multilinearity: the possible values are $a^3+(1-a)^3,a^2,a,1$. The square bound is attained at $(a,a,1)$. Complementing all literals gives the corresponding statement at the other end. Thus when $`v_c+2\delta\lt a^2`$, there is a literal with $`p_i\lt a`$ and another with $`p_j>1-a`$. **All** completions of the fiber bits of intermediate bias pass this clause, provided the strongly biased sites take their majority signs. This is stronger than requiring a good choice for every site.

In particular, from estimates of fiber means of a single perfect clone word with uniform additive error $`e<1/2-\sqrt{2\delta}`$, take the sign at $1/2$. Every base clause passes, including for adversarial estimation errors. Here means are probabilities of bit one before applying the literal sign. Sampling $`O(e^{-2}\log(n+2))`$ uniform clones per fiber gives the required simultaneous accuracy with high probability whenever such a word is available for queries. More generally, for any candidate of total lifted failure fraction $v$ and simultaneous error at most $`e<1/2`$, the decoded loss is at most $`v/((1/2-e)^2-2\delta)`$ when the denominator is positive. A failed estimated majority puts all three true literal probabilities above $1/2-e$ or all below $1/2+e$, with weak inequalities allowing ties. The square bound gives the claimed charge per failed batch. At exact means the denominator improves to $`1/4-2\delta`$. Arbitrarily inaccurate estimates on a subset of sites add at most the fraction of base tests incident to that subset to a valid rounding bound on the other tests. These statements require access to one consistent candidate or its aggregate means. Separate unconditioned estimates over a globally flip-symmetric law can all equal $1/2$.

## Determinants forced inside a single batch

Use the deterministic growing-girth signed NAE reduction with the freedom to choose its fixed box error $`\delta\le.008`$ small enough for soundness, and its degree parameter $`T\ge8192`$ large enough for its construction. Each base occurrence has three fibers of $K$ sites and $T$ candidate perfect matchings across them. At most $.002TK$ rows are trimmed. On the retained proper rows every pair of sites occurs at most once by the incidence girth. Let $`B_0`$ be the matrix of a single batch after up to another $.002TK$ arbitrary row deletions, with $N=3K$ columns, $a$ rows, and column degrees $`d_i\le T`$. The signs can even be chosen independently on all retained ports. For the Gram matrix,

```math
\frac{1}{N}\mathop{\mathrm{tr}}\nolimits\big((B_0^{\mathsf T}B_0/T-I)^2\big)
=\frac1N\sum_i(1-d_i/T)^2+\frac{6a}{NT^2}
\le f+2/T=:v_0,\qquad f=1-a/(TK)\le.004.
```

The diagonal estimate uses $`(1-d_i/T)^2\le1-d_i/T`$ and $`\sum_i d_i=3a`$. Every off-diagonal nonzero entry before division by $T$ is $`\pm1`$, and there are exactly $6a$ of them. In particular $`v_0<.00425`$. Write $`x_i`$ for the eigenvalues of $`B_0^{\mathsf T}B_0/T`$. Drop those below $1/4$; their fraction is at most $`16v_0/9<.008`$. The remaining $b$ eigenvalues have $`\sum_{\rm kept}(x_i-1)\ge -fN`$, since the untruncated sum is $-fN$ and dropped terms are negative. For $`x\ge 1/4`$, $`\log x\ge x-1-2(x-1)^2`$ by integrating the derivative of $`x-1-\log x`$ along the interval from one. Thus the product of the retained unnormalized eigenvalues is at least $`T^b\exp[-N(f+2v_0)]`$. Cauchy–Binet gives

```math
\sum_{|I|=|J|=b}\det(B_{0,I,J})^2\ \ge\ T^b e^{-N(f+2v_0)}.
```

Indeed the sum is the degree-$`b`$ elementary symmetric function of the Gram eigenvalues. There are $`\binom Nb\binom ab`$ terms. For $`\alpha=b/N\ge.992`$, the binary entropy bound gives $`\binom Nb\le e^{.047N}`$, and $`a\le TN/3`$ gives $`\binom ab\le(eT/(3\alpha))^b`$. At least one squared determinant has logarithm at least $`N[\alpha\log(3\alpha/e)-.047-f-2v_0]\gt .028N`$. Thus some minor has magnitude above $`e^{.014N}`$. The column count of three per triple is used in the factor $3/e$.

A deterministic algorithm locates a minor at least as large as the square root of this average. While more than $b$ columns remain, try each deletion and keep one that maximizes the average squared $b$-minor over the remaining rows and columns. These trial averages have mean equal to the current average, since every minor survives the same number of choices. Apply the same procedure to the rows until exactly $b$ remain. One can try all possible $b$ to avoid making a numerical spectral selection. Each sum is an integer coefficient of $`\det(I+z B_0^{\mathsf T}B_0)`$ on the current restriction. Interpolation or a characteristic polynomial computes it in polynomial bit time. The output minor can be checked by one integer determinant.

## A signed, robust certificate for the full lift

Write $`a_0`$ for the number of base occurrences after constant duplication, and $`d_0`$ for their fixed occurrence bound. Up to a fraction $.001$ of the full lifted rows may be deleted in advance. At least half of the batches still meet the extra-deletion budget, since each original batch contributed at most $TK$ rows. Greedily choose site-disjoint surviving base occurrences. Each choice rules out at most $`3d_0`$ occurrences, so at least $`a_0/(6d_0)`$ can be chosen. Put their square minors together. The resulting submatrix is block diagonal because a selected row uses only the three fibers of its base occurrence. Its determinant magnitude is at least $`\exp(\Omega(a_0K))`$, hence $`\exp(\Omega(n))`$ for the number $n$ of lifted sites. In fact $`n\le3a_0K`$. These are asymptotic claims at the specified fixed parameters. The local argument needs only the degree cap, retained count and absence of repeated pairs. [Lifted NAE source and its parameters](held-out-pair-correlations-on-signed-nae.md)

Let $A$ be this $`b'\times b'`$ full minor. It has $`\|A\|_2\le D_*=\sqrt{3d_0T}`$ by the maximum absolute row and column sums. For any TU matrix on the full row and column sets let $S$ be its restriction to this minor. If $`k=\mathop{\mathrm{rank}}\nolimits(A-S)`$, the decreasing singular values satisfy $`s_{i+k}(A)\le s_i(S)`$: in the min-max principle intersect the subspace for the bound on $S$ with $`\ker(A-S)`$, losing at most $k$ dimensions. The top $b'-k$ singular values of $S$ have product at most $`\binom{b'}k`$ by Cauchy–Binet, because all minors at that size have magnitude at most one. Consequently

```math
\exp(\Omega(n))\le |\det A|\le D_*^k\binom{b'}k.
```

The logarithm on the right is $o(n)$ for $k=o(n)$, as $`b'\le n`$ and $`D_*`$ is fixed. This proves the linear lower bound on rank distance and therefore on the number of rows in an affine TU decomposition of the printed matrix. The same proof works for comparison matrices whose square minors are all bounded by $`e^{o(n)}`$, multiplying the right side by this bound. The conclusion applies on both sides and already has a precursor above a single satisfiable base triple. An integral formulation with new variables or a quotient of the printed coordinates can have different minors. The result places no bound on such general formulations or on other ways of computing a word. [Finite checks](../experiments/integer_rounding_on_the_nae_clone_matrix.py)
