# A first orientation from the number of free extensions

December 16, 2026. QBIAS, family 947. Use the [actual activation](one-witness-from-the-average-over-forced-histories.md#one-activated-input) of a proper signed ternary formula on $n$ variables, all used. The input includes the formula, the supplied affine history, the parity mask and the trial information. We seek positive average correlation with the forced bit conditional on forcing. No sample of a surviving word, planted polarity, control supplying the sign of an unknown word, or starting assignment is provided.

There is a public operation under two numerical conditions on the formula. They concern how much the number of solutions exceeds a lower bound on one extension count, and the number of small eigenvalues of a matrix computed from the clauses. The procedure need never test the solution count. It can run on every formula. Outside the conditions its bias may vanish. This gives a restricted way to supply the input to [the single-slope construction](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md#a-comparison-of-algorithms) at the required history.

## The test on the clauses

Select in polynomial time a set $L$ of variables, called leaves, no two occurring together in a clause. All other variables are anchors. One rule used below greedily takes degree-two variables whose two rows are simultaneous negations of one another, skipping conflicts. The argument allows other public rules. A polynomial list of rules can be run at polynomial cost.

An anchor assignment $x$ extends precisely when it satisfies all anchor clauses and all resolvents obtained at each leaf between its two signs. These have width at most four. Indeed each incident clause whose two anchor literals are false demands one leaf value. Failure is exactly a conflict between two demands or a false anchor clause. On a viable $x$ each leaf is fixed or entirely free. The full fiber is a coordinate cube of size $`2^{e(x)}`$. Its dimension satisfies

```math
 e(x)\ \ge\ P(x)= |L| - \sum_{C\ {\rm incident\ to}\ L}
      [\text{both anchor literals in }C\text{ are false}].
```

Write $`P=z^\top A z`$ using $`z_i=(-1)^{x_i}`$, a fixed last spin $`+1`$ if needed for linear terms, and the rational symmetric matrix formed by splitting each mixed coefficient equally and distributing the constant uniformly on the diagonal. Write $h$ for the length of $z$, $`\lambda`$ for the smallest eigenvalue of $A$, and $`B=h\lambda`$. Let $W$ count the solutions to the original formula before hashing.

**Guarantee.** Fix a positive integer $C$ and a fixed positive rational $g$. Suppose $`W\gt 0`$ and

```math
 \log_2 W-B\le C\log_2 n,\qquad
 \#\{i:\lambda_i(A)\le\lambda+g\}\le C\log_2 n.                 \qquad (1)
```

Count eigenvalues with multiplicity. There is a uniform deterministic polynomial-time computation finding a full fiber of mass at least $`n^{-C}`$ under the uniform law on solutions. It gives a signed preparation with conditional score at least $`n^{-C}/288`$. For bounded occurrences the version allowed to touch the actual affine data register only by the controlled clause reflections has conditional score at least $`\Omega(n^{-C-1}\ln^2 n)`$. The powers of the runtime polynomial may depend on $`C,g`$. All clocks hold on NO instances and on histories making the source dead.

To see where the direction comes from, fix **any** viable $x$ in the proof. Then

```math
 B\le P(x)\le e(x)\le\log_2 W .
```

Thus the sum of squared components of $z$ above $`\lambda+g/3`$ is at most $`3C\log_2(n)/g`$. One must convert a near-subspace promise to a small list of centers from the matrix alone. Enumerating all choices of a logarithmic number of sites by their names can cost more than polynomial time.

## Computing a rational space

Use exact rational inertia to bracket $`\lambda`$ within $`g/100`$, starting with a row-sum bound. For example use symmetric elimination with a nonzero diagonal pivot, or create such a pivot by adding two coordinates with a nonzero off-diagonal entry when all diagonal entries vanish. Rational elimination has polynomial bit cost by the minor bounds, also using two-by-two pivots directly in the latter case. Place $`h+1`$ disjoint closed intervals of radius $`g/(100(h+1))`$ inside the known part of $`[\lambda+g/3,\lambda+2g/3]`$. Test for eigenvalues with inertia at both ends. Pick the center $`\theta`$ of an empty interval. Compute the number $k$ of eigenvalues below $`\theta`$, failing if above the allowed cap. A cap of $`C\lceil\log_2 n\rceil`$ suffices.

Let $`\Pi`$ be this lower spectral projection. Use a positive integer $`\Lambda`$ polynomially bounded and larger than $`\|A-\theta I\|`$, and compute

```math
 P_0=\left(I+\left(I+(A-\theta I)/\Lambda\right)^{2a}\right)^{-1}.
```

Take $a$ polynomial to make $`\|P_0-\Pi\|\le\epsilon=2^{-10(h+1)^2}`$. For example with $`v=g/(100(h+1)\Lambda)\lt 1`$, the errors are bounded by $`(1-v)^{2a}`$ and $`(1+v)^{-2a}`$. All entries have polynomial bit length by clearing denominators before powering and applying the determinant bounds.

Greedily retain $k$ columns of $`P_0`$, always maximizing squared residual to the preceding span. At each step a unit vector of the lower spectral space perpendicular to that span shows by summing squares that some column has residual norm at least $`(1-\epsilon)/\sqrt h`$. The retained matrix $U$ has operator norm at most one. Its volume, hence also its least singular value, is at least $`(2\sqrt h)^{-k}`$ by Gram–Schmidt. Every unit vector in its span is within $`\epsilon(2\sqrt h)^k`$ of the lower space. This holds the other way too by taking the square matrix of overlaps of two orthonormal bases and transposing it. Thus the squared distance $R$ of our $z$ to the span of $U$ is at most $`6C\log_2(n)/g+2`$. Only rational operations on $U$ are needed.

## No labels supplied

Grant [Chen and Price, COLT 2019, Theorem 1](https://proceedings.mlr.press/v99/chen19a/chen19a.pdf) for randomized active least squares and [Boutsidis, Drineas and Magdon-Ismail, SIAM J. Comput. 2014, Lemma 14](https://www.cs.purdue.edu/homes/pdrineas/documents/publications/Drineas_SICOMP_2014.pdf#page=11) for deterministic dual set spectral Frobenius sparsification. In particular the latter can control a specified linear price on sampled rows by using auxiliary vectors of squared lengths equal to the prices. We want a **public list** that handles every unknown binary label vector. Here are bit bounds and a deterministic derivation, using the lower barrier from [Batson, Spielman and Srivastava, Lemma 3.4](https://arxiv.org/pdf/0808.0163#page=11).

For any distribution $p$ on the $h$ rows set $`c_i=(p_i+1/h)/2`$. There is a nonnegative weight vector $w$ with at most $`6k`$ nonzeros such that

```math
 U^\top {\rm diag}(w)U\succeq U^\top U,\qquad
 \max_i w_i\le12h,\qquad \sum_i p_i w_i\le24 .
```

For the proof write $`G=U^\top U,\ v_i=G^{-1/2}U_{i,:}^\top`$, so $`\sum_i v_iv_i^\top=I`$. Start $`D=0,\ \ell=-k`$ and maintain $`D\succ\ell I`$ with $`\Phi={\rm tr}(D-\ell I)^{-1}\le1`$. Repeat $`6k`$ times. Raise the barrier to $`\ell'=\ell+1/3`$. Then $`Y=(D-\ell'I)^{-1}`$ exists and is positive definite since each old gap was at least one. Also $`{\rm tr}\,Y\le3/2`$ and $`0\lt {\rm tr}\,Y-\Phi\le{\rm tr}(Y^2)/3`$. Consequently the quantities

```math
 L_i=\frac{v_i^\top Y^2v_i}{{\rm tr}\,Y-\Phi}-v_i^\top Yv_i
```

sum to at least $`3-3/2`$. Choose any $i$ with $`L_i\ge c_i`$, put $`t=\lceil 1/c_i\rceil`$, and add $`t v_iv_i^\top`$ to $D$. The new potential at the raised barrier is at most the old one by the inverse rank-one update and $`1/t\le L_i`$. Sum the chosen multipliers at each row and divide by $k$ for $w$. The last barrier is $k$, each $`t\le2h`$, and $`c_i t\le2`$ on its step, proving the bounds. The computation stores $`G^{1/2}DG^{1/2}`$ by summing integer multiples of row outer products. For example in $`v_i^\top Y^2v_i`$ use the unnormalized row and replace $`Y^2`$ by $`Y_0 G Y_0`$, with $`Y_0=(G^{1/2}DG^{1/2}-\ell'G)^{-1}`$. No radicals are evaluated.

Start $`u_i=1`$ and produce $`h^2`$ such weight vectors, each time using $`p_i=u_i/\sum_j u_j`$ and multiplying $`u_i`$ by $`1+w_i/(12h)`$. This is rational with polynomial bit cost as every multiplier has denominator dividing $`12hk`$. The total grows by at most $`1+2/h`$ per round. Taking logs, using $`\ln(1+x)\ge x/2`$ on $`[0,1]`$, each coordinate's **average** weight is at most $`24h(\ln h+2h)/h^2\le72`$.

For each vector enumerate **all** sign assignments to its support and fit in the columns of $U$ by weighted least squares. These fits are unique by the matrix inequality. The public list contains a fit $f$ with $`\|z-f\|^2\le73R`$. Indeed for the ordinary projection $s$ of $z$, some choice of weights gives $`\|z-s\|_w^2\le72R`$ by averaging. Use the guess equal to the actual signs on those rows. Weighted orthogonality gives $`\|f-s\|_w^2\le72R`$, which dominates $`\|f-s\|^2`$. Ordinary orthogonality then gives the claim. Rounding each fitted entry by sign, with zero positive, makes at most $`73R`$ errors. Ignore any last homogeneous spin.

The [Lean check](../lean/OrientingUnknownClauseSigns.lean) formalizes the coordinate price from the growth bound and the enumeration argument from the domination inequality, the two normal equations and support conditions. It allows a different read set for each fit. The public list ranges over at most $`h^2 2^{6k}`$ guesses.

## The actual signed answer

At each center search out to an integer radius at least $`73(6C\lceil\log_2 n\rceil/g+2)`$, using the ceiling. Branch on which variable of a false clause or resolvent to flip. If a satisfying word is within the radius, one choice decreases its distance by one. This is the familiar search of a Hamming ball in [Dantsin et al., TCS 289 (2002), Lemmas 2 and 3](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/DantsinEtal02TCS.pdf#page=5), here on clauses of width at most four. The tree has polynomial size. Accept the first viable anchor assignment in a fixed order. Every returned fiber is large enough by (1). No counting oracle chooses among them.

Choose this fiber **before** reading the affine rows. At the supplied width $m$ solve those rows restricted to its free leaves by binary elimination. Verify a returned word $`x'`$ against the original signed clauses and the supplied affine rows. Return the true label $`z_0+h_0\cdot E(x')`$ modulo two using the supplied polarity $`z_0`$, mask $`h_0`$ and [original tag](one-witness-from-the-average-over-forced-histories.md#one-activated-input). Use the public trial construction, including the sign convention at the two outputs. Return a fresh fair bit on any failure.

For the lower bound only, consider width $`m=\lceil\log_2 W\rceil+1`$, in range since $`q\ge n+2`$. Each word alone survives with probability at least $`2^{-m}(1-(W-1)2^{-m})`$, by pairwise independence and a union bound. Different singleton events are disjoint, and $`1/4\lt W2^{-m}\le1/2`$. Thus with probability at least $`n^{-C}/8`$ at this width the supplied bucket is a singleton in the chosen fiber. Every mask is then forced. The width mass is at least $`1/(2q)`$ since $`q\ge8`$. Divide by the [upper bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) $`18/q`$ on forcing to obtain the claim. All verified outputs contribute positively on forced histories, including any other width or a forced bucket with several solutions.

The classical preprocessing, enumeration, row solve, evaluation of the tag and complete verification have polynomial clocks, including the precision and inactive widths. Reversible simulation stores the computation, copies its output and reverses all its steps. For a phase, apply a sign on the returned bit and use the full adjoint, including the conditional Hadamard for the failure coin. The clean matrix entry on a forced history is its true sign times the verified probability. This keeps the failure branch, charges both calls and supplies the inverse. There is no postselection.

For the restricted preparation, translate the actual verified word to the public affine basis, load that index as ordinary data with a success flag, then apply [the signed-clause transformation, equation (1)](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md#a-comparison-of-algorithms). It uses the genuine controlled reflections at $`\beta=(\ln n)/n`$ and logarithmic additional preparation work. The guess search, reversible preprocessing, control synthesis, random basis, final verification, sign and adjoint retain their costs. This yields the stated order because the data dimension is linear off a negligible set of forced histories, the price there is $`\Omega(\ln^2(n)/n)`$, and we choose the additive error smaller than $`n^{-C-2}`$. The verified data and the polarity are read after the transformation. The public formula supplies all inputs to this construction.

## Growing signed controls

Give each edge $`ij`$ of an anchor multigraph a distinct leaf, with two complementary rows. Write $`c_{ij}`$ for the xor of the two forbidden anchor values in either row. When $`x_i+x_j=c_{ij}`$ modulo two, exactly one value of the leaf is forced. Otherwise both work. Thus $`P=e`$ on every anchor word, and with $M$ the signed adjacency matrix adding $`(-1)^{c_{ij}}`$ per edge,

```math
 P=|L|/2-z^\top Mz/4,\qquad B=|L|/2-h\lambda_{\max}(M)/4.
```

Here is a connected family with exponentially many source words. Fix $`r\ge 9`$. In each of $b$ blocks place a clique on $r$ anchors. Make just edges $`12,34`$ negative, adding one extra positive edge at each of $`13,14,23,24`$. Between blocks join corresponding anchors along a loopless regular multigraph of constant degree $D$ with a fixed positive gap above the nonprincipal adjacency eigenvalues. These external edges are positive. Such graphs exist at growing sizes. For instance take the bipartite double cover of a four-regular graph from [Friedman, Theorem 1.1](https://arxiv.org/pdf/cs/0405020#page=2) with absolute nonprincipal bound $`2\sqrt3+1/4`$. The cover has adjacency with the original matrix in both off-diagonal blocks, including any diagonal multiplicities. Each edge receives its own leaf regardless of multiplicity.

The internal perturbation has zero row sum and norm at most four by absolute row sums, so each internal adjacency has top value $`r-1`$ with constant eigenvector and all remaining eigenvalues at most three. The full matrix is a Kronecker sum. Its top is $`r-1+D`$ with constant gap, giving $`B=2b`$ and one bottom direction for $A$. The negative triangles preclude switching all edges positive. Add bounded-occurrence proper anchor constraints leaving two complementary words, constant except at the same one vertex in the first block with local index $`5`$. For example enforce their parity differences on a spanning path, replacing each binary clause by its two ternary extensions of opposite polarity on the next distinct anchor in cyclic order. All anchor degrees stay bounded for fixed $`r,D`$. Both signs of the top eigenvector fail. The dimension at either viable word is $`2b+r-1+D`$, since the exceptional vertex toggles only positive edges. Thus $`\log_2 W-B=r+D`$. Independent renaming, reversal of variables, ordering of rows and ordering of the literals do not change these tests. Neither the formula class of (1) nor the search procedure requires a path of equalities. The path makes the comparison transparent and also gives an easy separate classical solution on this example.

There is a direct failure at large multiplicity. Remove the anchor constraints while keeping the same growing connected signed graph. Every anchor choice extends. The bare search can stop at a leading sign with dimension $`2b`$. **Even an optimal polynomial list of anchor words fixed before the affine rows fails** if success requires a surviving extension in that list. Indeed let $`d_*`$ be the largest fiber dimension, and $`\Delta`$ the maximum anchor degree in the graph. A flip decreases the dimension by at most $`\Delta`$. Summing over all subsets flipped from a maximizer gives

```math
 W\ge 2^{d_*}(1+2^{-\Delta})^h.
```

Write $`\delta=\log_2(1+2^{-\Delta})/2`$. For $`m\le d_*+\delta h`$ the expected number of survivors $`W2^{-m}`$ is exponentially large. Pairwise independence bounds the probability of fewer than half the expectation by $`4/(W2^{-m})`$. On any remaining set of size $s$, the fresh mask forces all distinct tags to agree with probability at most $`1/s`$, by the squared mean of their signs. For larger $m$ each listed cube survives with probability at most $`2^{d_*-m}`$. A union bound and division by the inverse-polynomial forcing probability still leave exponentially little. This lower bound allows randomized preselected lists. It leaves open methods using the supplied rows to choose a new anchor.

## Exact controls and scope

The [rational replay](../experiments/charging_free_extensions_to_orient_public_signed_clauses.py) checks all 128 label vectors on a seven-row space. The largest best-fit loss ratio is $`87361/31625`$. In two signed scramblings of ten variables the anchor matrix has eigenvalues $`\pm 1,\pm\sqrt5`$. The replay uses the fixed split at two and the degree-64 rational approximation, and checks radius one. Each formula has twelve words. The returned fiber has four.

All twelve actual tags have binary rank twelve in the registered construction. For each subset, the probability it survives $m$ independent affine rows is $`2^{-m j}`$, with $j$ the rank after prefixing a one to each word. Inverting on subsets gives the exact surviving set distribution. For a nonempty set of size $s$ the independent mask forces agreement with probability $`2^{1-s}`$ here. At the registered width mixture both controls have forcing probability about $`0.09052`$ and conditional score $`0.4146253294`$. The replay also verifies 32 complete signed trials on the two 17,845-name activations with 69,715 base clauses each, including dead histories, missed nonempty buckets, successful singleton and multiple-survivor cases. It checks the sign and inverse on the computed index and coin. The raw reflection compilation is granted from the earlier proof.

Run `PYTHONPATH=experiments python3 experiments/charging_free_extensions_to_orient_public_signed_clauses.py`. From the sibling Mathlib workspace use `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OrientingUnknownClauseSigns.lean`. Under Lean 4.19.0 the declarations `OrientingUnknownClauseSigns.price`, `oneFit` and `list` report only `propext`, `Classical.choice` and `Quot.sound`. Spectral extraction, construction of the sparse weights and the reduction to the forced law are handwritten.

The search removes a supplied orientation on (1). A formula with no detected leaves can have $`A=0`$ of full bottom multiplicity. Even a one-dimensional bottom space can give the failure just shown. No public choice guaranteeing a first advantage on arbitrary satisfiable bounded-occurrence inputs has been proved. QBIAS and both class objectives remain open.
