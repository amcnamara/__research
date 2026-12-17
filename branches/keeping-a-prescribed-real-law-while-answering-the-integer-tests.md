# Keeping a prescribed real law while answering the integer tests

December 17, 2026. BIAS, family 947, r1876. Working proof.

For a determinant comparison involving actual raw measurement chains we need exact cancellation on the old letters. An odd number of equally likely letters cannot give a balanced bit. There are two issues with changing to an even alphabet. An odd sum of singleton weights on an even number of letters cannot use just odd integers. Also the positive table of interest may change if one adds dedicated positive witnesses for every observed history.

Here we keep a **prescribed** mixture of the positive base tables. It suffices to give positive mass to every surviving primitive path. We also allow 32 equally likely digits in the real calculations, preserving all the signed arithmetic including at the prime two.

## Normalized rows with a zero singleton

Use residues modulo 32, allowing translated sums zero through seven. Occurrences on the quotient rows can have sign one or minus one, accounted for by relabeling each occurrence. Use alternating singleton weights $`1,-1,\ldots,1`$ at digits zero through 30 and weight zero at 31. They sum to one. Write $w$ for these weights, permuted into the appropriate coordinates of each row.

Instead of forming a row mass and dividing by three singleton weights, construct the normalized factor $D$ directly. It must vanish on illegal records and obey
```math
                     \sum_x w(x)D(x,y,z)=1                            \qquad (1)
```
for every $y,z$ and similarly in the other directions, **including when a fixed letter has weight zero**.

Start with $D$ identically one. Process forbidden records in decreasing order of translated sum, from 31 down to eight. For a top coordinate $i$ take the first predecessor $j$ at distance one or two below it in translated coordinates whose singleton weight is a unit. With $`\delta_i`$ denoting the indicator of digit $i$, put
```math
                 F_i=\delta_i-\frac{w(i)}{w(j)}\delta_j.
```
Use the corresponding definition on each axis. Subtract the current entry times the product of the three factors. This cancels the entry. Each one-dimensional weighted sum of the change is zero, proving (1). Every other affected record decreases its translated sum by between one and six, with no wrap. The resulting normalized row is integral. For the positive real maps use uniform singletons and factor four on allowed triples and zero elsewhere. This choice also satisfies (1).

For closed domains $`X\subseteq U`$, use extension weights
```math
          \prod_{i\in U\setminus X} w_i(u_i)
          \prod_{j\in E(U)\setminus E(X)} D_j(u_j).
```
The [two-way elimination proof](one-false-pin-for-local-real-and-dynamic-field-tests.md#extension-kernels) employs exactly (1). It never needs an inverse of a singleton on a previously assigned site. Thus extension, component decomposition, change of kernels, local truth on all legal records, and lifting of a multiplication to component coordinates work as before. These include the integer coordinates used for unrestricted precision, with no exception at zero-weight records.

For the unrestricted low-degree rule, the [weight specialization](why-higher-powers-of-two-still-lose-the-measured-address.md#why-the-old-quadratic-premises-can-use-composite-rings) still works. For a target letter $a$ use $`(1-t)\delta_a+t w`$ in formal Laurent series. At the previous unit positions these are signed $t$ or have constant term one, hence are units over every coefficient ring used. At the other position no division is needed. The same predecessor choices construct (1). After elimination the expectation on the indicated two-color terms uses only products of the singleton weights. It is a polynomial with the desired value at constant coefficient. This proves the same pointwise vanishing. This argument works also for the two-group specialization over fields.

Consequently the [integer vectors at arbitrary precision](why-higher-powers-of-two-still-lose-the-measured-address.md#the-integer-coordinates-used-for-a-line) and the [matched table construction](what-the-positive-and-integer-address-tables-can-imply-together.md) apply. In particular we retain integer linear combinations over the **ordinary integers** in the binomial argument. The rational positive maps do have even denominators. The [previous sharp upper bound on their exponents](when-prefix-probabilities-agree-across-the-actual-address-trials.md#how-much-divisibility-do-the-prefixes-force) used the odd alphabet and is not asserted for the new one.

[SignedKernelsOnThirtyTwoLetters.lean](../lean/SignedKernelsOnThirtyTwoLetters.lean) at `6f924a878` checks the alternating sum, predecessor units, single-axis updates and descending support for the digit order with zero at 31. In another permuted order there is still just one missing unit. Use the first of the preceding two that is present. Use inverse unit weights over the Laurent ring.


## A unit of signed mass on a live path

Use the [adaptive history rules and budgets](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#the-proof-and-its-budget). This argument works also on the original 29-letter family. Suppose the base constructions in a positive rational mixture suffice in the following sense. For every live history $H$ there is a primitive path indicator $J$ of cost at most $K$ implying $H$ with positive mass in some base $i$. Paths for several trees are taken jointly. They need not have mass one.

Let $`\mathcal L_i`$ be the signed lattice in that base. For each prime $p$ there is a $`Z\in\mathcal L_i`$ for which $`Z(J)`$ is nonzero modulo $p$. Otherwise $`J=0`$ would meet the base invariant in that field by the [linear tests on the lattice](what-the-positive-and-integer-address-tables-can-imply-together.md#simultaneously-testing-all-linear-conditions). By [local truth](why-higher-powers-of-two-still-lose-the-measured-address.md#mixing-the-rules) the indicator would be zero on every legal assignment of the common small closure at every value of its free independent readings. It takes only the values zero and one. The same indicator would then have zero positive mass, a contradiction. This step includes characteristic two.

The ideal in the integers generated by all $`Z(J)`$ therefore contains one. Choose finitely many such evaluations and integers $`c_j`$ with $`\sum_j c_j Z_j(J)=1`$. Set
```math
                    W_H(f)=\sum_j c_j Z_j(Jf).                      \qquad (2)
```
This is an integral mass-one evaluation. Since $`JI_H=J`$, insertion of the history indicator has no effect. There is no division by the positive mass or by a signed mass.

Use (2) in place of the dedicated signed anchor in [the conditional lattice](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#moving-the-mass-without-dividing-the-integers). The changes to that argument are as follows.

* The inductive assertion at a history is the base invariant on its guarded lines in **every** base. Thus (2) kills each required equation by inserting $J$ as a multiplier of the guarded line. The original localization generators $`Z(I_Hf)+(1-Z(I_H))W_H(f)`$ still recover the full guarded assertion by subtracting the anchor term.
* For rational arguments of positive weights integral on that conditional lattice, the guarded arguments are integral on every base lattice. To verify the binomial step at (2), include $J$ itself as an additional argument with order one in the [base divided product rule](what-the-positive-and-integer-address-tables-can-imply-together.md#divided-products-are-integral-on-the-lattice). Multiplying the guarded binomial product by $J$ then has exactly the desired value since $`JI_H=J`$. Take the integer combination. This uses at most $`2Ke+K`$ primitive weight. The same localization argument works on all generators.
* If a conditional squared norm vanishes in the mixture it vanishes in each base. Against every summand in (2) we can multiply the resulting zero-vector line by $J$ as well as the other needed indicators and columns. Thus all the kernel containments used in the perturbation survive. The budget $`4K(e+2K+1)\lt d`$ covers these multiplications. The remaining progression and diagonal arguments are unchanged.

This proves the full induction for the original prescribed mixture. In particular we may use exactly that positive root and match all the signed tables at once. An arbitrary law with a specified support would not suffice. The hypotheses concern a mixture of the base constructions with their class vectors and lattices.

[NormalizingAnObservedHistory.lean](../lean/NormalizingAnObservedHistory.lean) at `17b7c7d70` checks the finite integer combination from the prime tests and its mass and localization identities. Both Lean files used 4.19 with trust zero and standard axioms. The transfer of the kernel and proof rules is a mathematical argument here.


## Keeping all observed paths on the signed print

Use the [bounded-degree planting](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md#a-bounded-degree-source-with-a-unique-old-word) now modulo 32. Use 32 one-hot bits and 29 split bits per letter and
```math
                      N=3\left\lfloor\frac{n-3}{183}\right\rfloor .
```
Three is a unit modulo 32. In the large-change count replace 28 by 31 and the union bound over 29 choices per letter by 32. The small-change count is unchanged. The construction again has a unique old word and all the expansion, spacing and girth requirements. The old clauses may be used with the outer guard fixed to zero or with its private contradiction removed and the markers zero, for both genuine endpoint displays. For keeping eight translated sums after contraction, note that every remaining row avoids every center, so all its original occurrences are at their base values.

Here is how to satisfy the hypothesis on the primitive paths **while retaining the uncontracted uniform old law**. Fix a live primitive path. In the [small test](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#a-small-test-before-the-private-changes) let $Y$ include all raw outputs and the path readings. Take the corresponding held set $U$ of size $`O((K+R)N^{1/5})`$. It is coarse closed, since every nonempty family of outside rows in range adds more than $`15/8`$ times its size. This use of coarse closure allows a generator as large as $U$, still within the old budget. Fix a legal pattern on $U$ and raw answers realizing (1) of that test.

For the actual **base** fix just the raw answers and perform the [star construction](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md#keep-the-measurements-adjustable-without-changing-small-tables) with no held sites, requiring only that the centers themselves avoid $U$. Discarding $`O(|U|)`$ vertices does not change the estimates for raw combinations and long parities. **We allow neighbors of the held set as centers.** This matters since a nonconstant path combination might have most of its remaining support at such neighbors.

Also ask that **at least one** of the good class vectors realize the full image on $Y$ outside $U$. Every combination nonconstant there has more than $`N^{1/5}`$ supported sites there. Use the independent mark and double-class argument on those sites. There are at most $`2^{R+K}`$ combinations. The probability of failing this extra assertion in a joint draw of centers and classes is at most $`\exp(-\Omega(N^{1/5}))`$. In contrast the bad vectors used for the marginal correction have joint probability at most $`\exp(-\Omega(N^{11/20}))`$. Choose a fixed center set for which the latter probability stays exponentially small at that scale and the former is less than one half, by Markov's inequality. In the reproducing calculation remove only the vectors failing the raw or long parity requirements. This leaves **positive weight** on a vector realizing the extra assertion.

The quotient map on $U$ is injective even though one of its letters may be paired with an outside letter. A pair inside $U$ would force its center inside by closure. The [strict two-threshold count](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#two-closure-thresholds) shows that its image is fine closed with exactly the old internal rows. Each coordinate change on $U$ is invertible for fixed classes, independently of the private bits. Thus the selected legal pattern has positive mass. At each formal assignment extending it, the private bits give the full required image on $Y$. All points of that image compatible with the fixed raw answers have positive conditional probability. Equivalently, compute the path indicator inside the common small closure of the zero residual masks together with the image of $U$. Its projection onto the legal pattern has positive mass, with the independent remaining readings averaged uniformly. This last argument uses only local positive measures.

For this path use **all** raw answers compatible with the aggregate alone with uniform weights within a good vector. Thus the indicated solution of the small test is included. For the other paths do the same, and mix the resulting laws with positive rational weights. Every live path has a witness of positive mass. The first part of the star argument preserves the old law through degree $`2b`$ in **each** of these mixtures, since it needs only the unconditional marginal on small sets of stars. Neither an extrapolation of that real law nor any extra point-mass path is required. The signed anchors (2) complete the proof.

This gives the [same entropy and determinant comparison](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md#two-optimization-tests) at the new alphabet, in particular the exponentially small signed gap for the specified old optima. It supplies a useful further freedom. Additional requirements may be included in the bad-vector estimate if the same small error and marginal repair apply. No claim on arbitrary algorithms or on the class question follows.
