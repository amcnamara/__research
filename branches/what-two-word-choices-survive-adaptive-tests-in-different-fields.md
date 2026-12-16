# What two-word choices survive adaptive tests in different fields?

December 16, 2026. Family 947, BIAS. The [binary chooser](adding-the-forbidden-patterns-to-find-a-separating-bit.md) can certify a perfect position on a family that defeats the [sparse real comparison](why-a-short-certificate-can-reject-every-corrected-cut.md). Try to keep that gain by testing parity after parity, carrying forward excluded patterns, and allowing different fields at different stages.

On the [new proper prints](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#an-explicit-print) these operations together can fail to certify **even half**. This remains true with access to arbitrary running sums of the parities in any order. It holds even when the candidate positions actually separate the true pair on every draw. We give the scope in detail because this is a limit on how to **select by certification**. The same limits have not been proved for choosing directly from the clauses.

## The proposed stronger rule and its failure

Use one of the expanding prints on $`N=1542n-1`$ positions. It has exactly two solutions. A candidate distribution on $m$ cuts may be chosen arbitrarily after reading all clauses. Use

```math
 s_i(X)=(-1)^{a_i\cdot X+\phi_i(X_{J_i})},\qquad |J_i|\le h,\qquad
 S(X,Y)=\sum_{i=1}^m w_i s_i(X)s_i(Y),
```

with nonnegative real weights summing to one. All transmitted functions are on the whole cube, including the auxiliary wires. For two distinct solutions $X$ and $Y$, probability at least $p$ of separation is equivalent to $`S\le 1-2p`$.

One rule is to choose a candidate only if it is certified at least as good as the ordinary fair parity, then mix or optimize among the candidates. Another is to find a short sequence of readings whose values certify that at most one word can remain. These rules can use the following case distinctions **inside the proof**. Actual candidate weights and cuts are fixed across the cases. The chooser is not given bits of either solution.

- A binary proof tree can split on any affine bit of the pair $X$ and $Y$, chosen after the previous replies. A corrected cut can be handled by asking its linear part and all its correction arguments. Keep the actual path tests, including their values.
- Allow a vocabulary of affine bits in the original two lists. This includes the raw positions, partial sums of arbitrary dense parities, and complemented names. Each such bit has its specified value as a function everywhere. One may check identities on the full cube with those definitions substituted. In particular one may use the physical XOR gates and their equations. This does not grant arbitrary new Boolean gates.
- On a path one can learn that a pattern on a small list of vocabulary bits is impossible, by pinning those values and obtaining a contradiction. The prohibition of the pattern is then available in **any** field on this branch or a descendant. Permit arbitrarily many alternations subject to the budgets below. This covers excluding any collection of small tuples, even using several fields on the same tuple.
- A branch can be closed by contradiction, or by proving the required margin. In a test requiring the words to be distinct one may give separate proofs for each possible differing position, covering them all. A candidate does not get told such a position.

The following are the two allowed forms of proof in a test.

**Field test.** Use polynomial calculus over any field, on Boolean points. Start from zero equations for individual clause violations on either list, path and trial violations, any permitted differing-position test, and prohibited pattern indicators already obtained. Allow linear combinations, multiplication by a vocabulary variable, and exact simplification as functions. A contradiction derives one equal to zero. Limit degree in the vocabulary as specified below. Ordinary polynomial calculus with Boolean axioms is included. We will use a separate reduction for characteristic two. There is no common characteristic across tests.

**Real test.** For a target function $P$, show the identity on the full cube

```math
 P=\sum Q^2 + H\sum R^2 + \sum_E U_E E,\qquad
 H=\sum_j [X_j\ne Y_j]-1 .
```

Here $E$ ranges over the same violations, including the learned prohibitions and any explicit pins. For contradiction use $`P=-1`$. For the final margin use $`P=1-2p-S`$. Charge the sign characters used in $Q$, $R$ and $`U_E`$ on the original pair, before squaring or multiplying. Dense affine signs cost one. The sign of an AND correction on two positions together with a dense parity costs at most four. This test also covers a final sum of squares of small degree in the vocabulary.

**Bound.** For all sufficiently large instances of this family there is no such proof at

```math
 p=\frac12-\frac1{4m}
```

or above, in the following range. Use $`\log_2 m,h=o(n)`$, tree depth $`o(n)`$, at most $`o(n)`$ positions per learned or tested pattern, and total charge $`2^{o(n)}`$ in the real tests. For a field calculus of degree $d$ on $M$ vocabulary bits use

```math
 \log_2\left(\sum_{j=0}^{d+1}\binom Mj\right)=o(n).
```

A common vocabulary covers all fields and nodes. This includes polynomially many dense forms and $`d=o(n/\log n)`$, or only linearly many forms and $`d=o(n)`$. There is no bound on the number of field derivation lines. The number of possible small patterns used in the proof, counting choices of addressed sets, must also be $`2^{o(n)}`$. All these bounds work with sufficiently small fixed linear rates for the stated sublinear costs, counting logarithms of the subexponential budgets.

In particular a field-only search for a single separating bit can branch on that bit at the two inputs and try to refute both equal-value cases. The other cases have an immediate real proof of separation. The bound rules this out. More generally it excludes any such shallow tree certifying injectivity of its transcript on solutions by testing that two distinct solutions cannot follow the same path. We prove the latter directly below. The elementary binary chooser fits this test when it succeeds. For each equal-value trial its unit propagations either give a contradiction or identify all coordinates of both copies, contradicting each possible differing bit.

## One set of choices for every path

Use the notation, the scale $D$, the core reductions and the real moments of [the construction](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#closure-and-extension). Suppose there is a proof. For the analysis substitute any two **nonconstant old labels**, so both copies are active. The old controller bits have their correct deterministic values for their own labels. Use identical private selectors, core bits $y$ and free bits $f$ on both sides. A vocabulary sign becomes

```math
 \chi\longmapsto \pm\rho(y)\chi_V(f).
```

Here the outside sign can depend on both old labels. The folded incidence mask, and hence the choice required of the selectors, does not depend on them.

We spell out the finite union being used in the [support estimate](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#what-a-printed-sign-becomes). Include the following masks as parities of raw positions.

1. Zero, all vocabulary signs, sums of up to $`d+1`$ vocabulary signs for the field calculations, and the listed real proof terms. Include every expansion of a candidate sign, using at most $`2^h`$ terms per candidate.
2. At every path, include all sums of its tests together with any two relevant local patterns, their subsets and any one raw clause or differing-bit test. This includes all sums for the equations of one transcript with an additional attempted pin and one previously forbidden pattern.
3. Include sums of up to ten of these masks, allowing repetitions. In particular this covers all pair differences after multiplying by path indicators, and the three-term differences between two representatives and a multiplying sign used below.

The total is $`2^{o(n)}`$. Pass to the folded incidence masks and fix choices meeting the estimate simultaneously. The factor for the many possible old labels is **one**. Only signs of coefficients change. Older tests, a new attempted pin, and all the real and field proofs are now being examined under the same substitution.

Write

```math
 \Lambda(F)=L\big(\mathbb E_f F(y,f)\big)
```

for functions after substitution, where the average over the free bits is uniform. We reuse a function symbol for its substituted version. No actual common assignment to the core is assumed.

## Support of a system of parity readings

Let $B$ be the indicator of any listed simultaneous system of path and local pins on vocabulary bits. Its form after substitution is

```math
 B=[Af=b(y)]
```

over the binary field. The matrix has fixed rank $r$. The rows of $A$ record free masks. All dependence on $y$ and the old labels is in the right side. Let $J$ indicate consistency as a system for $f$. By elimination this is exactly the conjunction of equations coming from binary row combinations with zero free mask. By the union part of the support estimate, $J$ is a function of one set $P$ of at most $`4D`$ core indices. Thus

```math
 \Lambda(B)=2^{-r}L(J)\ge0.
```

This number is positive exactly when $J$ is one somewhere on the assignments satisfying the clauses internal to $`C(P)`$. In particular a zero-mass event remains zero under any additional listed pins, by splitting it into disjoint cells with nonnegative masses. The condition here is on whole lists of readings. Merely testing the support of each reading separately would miss the relations.

## Real proof lines at positive mass

On the listed masks the form $`\Lambda`$ is positive on squares, including after multiplying the polynomial inside the square by $B$. In fact group the character terms by their free mask $V$. Cross terms between groups disappear on averaging. In each group multiply every term by the same representative hard sign $`\rho_V(y)`$ from one term. Its square is one. Every resulting sign on the core is now a product with cancelling free masks, so it depends on at most $`2D`$ indices. This bounds the degree of the entire sum in that group even though the union of the supports may be large. Apply positivity of $L$ to its square. This proves the assertion.

For a zero-mass pin indicator $`A'`$ the same positivity on the joint list implies

```math
 \Lambda(A'U)=0
```

for every relevant multiplier $U$. Indeed the square of the indicator has value zero. Use the nonnegative quadratic in the real scalar $t$ obtained from the square of $`A'+tU`$.

Fix two distinct old labels and a system $B$ of positive mass. An individual printed violation in either copy has mass zero. It is identically zero or the violation of an internal core clause on four indices. The latter has zero mass by the local support of $L$. Suppose every learned prohibition under earlier tests has zero mass when intersected with its own path. The same is true on intersecting with $B$ if $B$ refines that path. Each explicit pin violation vanishes on $B$. If separate proofs are used for differing positions, take an old position of difference. It is a constant difference throughout.

Multiply the real identity by $B$ and apply $`\Lambda`$. All ideal terms give zero by the preceding test, and $`BQ^2=(BQ)^2`$ gives nonnegative value. One differing old bit cancels the negative constant of $H$. Each remaining summand of $`BHR^2`$ is a square with the associated disagreement indicator inside it. Thus a real contradiction is impossible, and a final margin requires $`\Lambda(BP)\ge0`$.

## Field proof lines at the same positive mass

We must also exclude a field derivation of one equal to zero. A real expectation alone cannot do this over a field of positive characteristic. For each field we construct a linear reduction $`\mathcal T`$ with three properties on the listed calculations.

1. $`\mathcal T(B)=0`$ exactly for the systems of zero mass.
2. Zero under reduction is preserved under multiplication by a vocabulary bit in a field derivation with the extra factor $B$ present.
3. The reduction respects equality on the entire cube and linear combinations.

Given these properties, multiply each equation of a field proof by $B$. Axiom terms vanish under reduction by property one, for the same reasons as in the real test. For example, a prohibited pattern times $B$ is just another system of pins. The defining equations of the vocabulary are already identities. Linear combinations and multiplication preserve zero by properties two and three. A contradiction would give $`\mathcal T(B)=0`$, impossible. This argument is about **derivations**, not only identities presented as sums of multiples of the original constraints.

### Characteristic two

Every raw bit after substitution has degree at most two in $y$ and $f$. Every vocabulary bit retains degree at most two in characteristic two, even a very long XOR. Expand as a multilinear polynomial in $f$ and apply the [core reduction](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#reduction-over-any-field) $R$ to every coefficient in $y$. This defines $`\mathcal T`$. Its multiplication property follows coefficient by coefficient from that of $R$. The total degree after including $B$ and one multiplying bit is at most twice the sum of the number of pins, the degree budget and one. This is eventually less than $`100D`$. For this assertion we may take $`d\le M`$, since the Boolean representation is multilinear.

To see property one, choose $r$ independent rows of $A$. As Boolean functions $B$ equals $J$ times the indicator of these $r$ equations. The latter indicator is the product of affine factors in $f$, each with a core part of degree at most two. In the product the coefficient of the free monomial on $r$ pivot columns is the determinant of the corresponding invertible binary matrix, hence one. To contribute to this monomial, every factor has to supply a different free variable. The characteristic removes the permutation signs. Therefore the coefficient for $B$ there is exactly $J$, even in the empty-rank case. It reduces to a nonzero polynomial exactly when the local consistency condition is met. If it reduces to zero, all other coefficients reduce to zero too by multiplication, since $J$ has degree at most $`4D`$ and the product uses at most $`2r`$ further degrees. This proves the criterion.

### Every other characteristic

The sign characters are a basis on the free cube. For each free mask $V$ occurring among the test terms fix one representative hard sign $`\rho_V`$ as for the real test, using one for the empty mask. Take one common choice over **all** relevant field lines multiplied by the system $B$, and their constituent characters, including the pin indicators themselves. For

```math
 F=\sum_V F_V(y)\chi_V(f)
```

define the vector

```math
 \mathcal T(F)_V=R(\rho_V F_V).
```

Each entry inside $R$ is a sum of terms of degree at most $`2D`$ by the support bound on differences. Products by an additional vocabulary sign $`\sigma(y)\chi_W(f)`$ move a coefficient at $V$ to $`V+W`$. The normalized coefficient is multiplied by

```math
 \rho_{V+W}\,\sigma\,\rho_V.
```

This has degree at most $`2D`$ by the **three-mask** comparison. Thus multiplication preserves zero by the property of $R$. Using each bit as one half of one minus its sign proves the needed rule. Linearity uses the same representative for a given free mask. Even if a resulting character cancels before writing the next line, include its uncombined mask when fixing these representatives. This only requires the already counted products by one further vocabulary sign.

The empty coefficient of $B$ is $`2^{-r}J`$, where the power of two is invertible in the field. Every other coefficient is zero or this same expression times a sign of a combination of the independent rows. Indeed on a consistent coset the character averages to zero unless its mask is in the row space, in which case it is constant there. This is an identity over the field by summing signs, with no order comparison in that field. After multiplying by the representative the extra sign has degree at most $`2D`$. Hence all coefficients reduce to zero exactly when $J$ does. This proves property one in the remaining characteristics.

## Sharing the exclusions

Consider in order each prohibition asserted by a certificate. If the system consisting of its path and the proposed forbidden pattern had positive mass, neither real nor field contradiction would be possible under it. Initial violations have zero mass. Prior learned violations pass by induction, since the new path refines their path. Consequently every prohibition is valid in this common mass test. Extensions of zero events retain zero mass. This argument applies to any finite iteration, including reconsidering already inspected patterns after new ones have been eliminated.

The information passed is the exclusion of small patterns on the vocabulary. It can include all the failures of any relation on a small set of positions, by excluding its individual bad tuples. Exchanging arbitrary **dense equations as facts in another characteristic** has not been justified. A degree bound on a line of a field proof alone would not bound the number of arguments of its truth table.

## A single branch with many pairs

Begin with the $`2^n-2`$ nonconstant old labels and the empty path of mass one. Maintain a set of labels for which **all ordered distinct pairs** have exactly the same path indicator $B$ as a function of the common $y$ and $f$.

At a query, the old contribution to its affine bit is the sum of a function of the first label, a function of the second label and a constant. These functions may include the entire old controller circuit. Keep a largest cell according to the two individual bits, losing at most a factor four in the number of labels. The remaining contribution, from the common active positions, is independent of which two labels in the cell are used. The two new indicators partition $B$, and their masses are nonnegative. Take whichever answer has larger mass.

At every step the retained indicator has positive mass. For each distinct pair in the cell the impossibility of contradictions just proved applies. There remain at least

```math
 (2^n-2)\,4^{-\mathrm{depth}}
```

labels at the selected leaf. This already disproves the proposed injectivity test. For a tree on one word, if two solutions must reach the same path to be compared, keep the old contribution to each question fixed in the same manner. Both occurrences then have identical active contributions and identical replies. This argument only rules out closing all such leaves by the specified tests.

It remains to see why a short weighted list cannot earn even the weakened margin. Pick a heaviest index $j$. Among the surviving labels, freeze the old contribution to the linear part of its sign, and all the old or controller arguments of its correction, by keeping a largest cell. This loses at most a further factor $`2^{1+h}`$. There are still at least $`2m`$ labels. Take exactly that many, forming a set $T$.

For each $i$, write $`s_i[t]`$ for its substituted sign on label $t$. The heaviest sign is now **the very same function** of $y$ and $f$ on every label in $T$. Define real numbers

```math
 K_i(t,u)=\frac{\Lambda(B\,s_i[t]s_i[u])}{\Lambda(B)} .
```

Each diagonal is one, the entire matrix for $j$ is one, and each matrix has nonnegative sum of entries by applying positivity to the square of $`B\sum_{t\in T}s_i[t]`$. The support bound applies even in this last sum. Although many labels occur, they only alter coefficients of the same listed masks.

By [HeavyCutInOneTable.obstruction](../lean/HeavyCutInOneTable.lean), some distinct pair in $T$ has

```math
 \sum_i w_i K_i(t,u)\gt\frac1{2m}.
```

Indeed the total is at least $`(2m)^2/m=4m`$ from the heaviest matrix alone. The diagonal accounts for $`2m`$. The pair contradicts the real margin required on the leaf, even at $`p=1/2-1/(4m)`$. This proves the bound. The formal labels were used to refute an asserted certificate. They are **not** satisfying inputs.

## Comparison and precise escape

The [previous real test](why-a-short-certificate-can-reject-every-corrected-cut.md) already allowed sparse products of dense signs. Its concrete charged grid admits a short binary calculation, as [the public test shows](adding-the-forbidden-patterns-to-find-a-separating-bit.md). Replacing that grid and preserving one collection of impossible patterns across field changes is essential here.

The prior comparisons used polynomial calculus modulo distinct primes, CSP closure and ideal reduction, resolution over parities, and sparse Fourier proofs.

- [Berkholz and Grohe, Sections 5 and 6](https://arxiv.org/pdf/1607.04287#page=16) give examples hard simultaneously for polynomial calculus over all prime fields. A different restriction for each characteristic would not suffice to transport learned patterns.
- [Conneryd, Ghannane and Pang, Lemma 4.2](https://arxiv.org/pdf/2511.17272#page=15) supply the reduction framework used on the core. The further step uses a common support for both the real masses and the kernels of the field reductions on a system of dense parity tests.
- [Sokolov, Theorem 4.2](https://jakobnordstrom.se/docs/publications/Sokolov20_SemialgebraicProofs.pdf) concerns lifting refutations in the Fourier basis. The weighting and normalization of each branch here must survive this lift.
- [Braun, November 2026 preprint v2, Theorem 6.9 and Lemma 7.6](https://arxiv.org/pdf/2609.23015v2#page=23) use blocks of extension variables to transfer a proof about bit pigeonholes. General indicators of high-rank affine systems need not be cheap affine **bits** in the present vocabulary. We have no bound here on arbitrary proofs in resolution over parities or on unrestricted extensions.

These are comparisons of scope. Priority of the combined argument is unreviewed. The Lean verification used here covers the finite real averaging and signed-block implications. The support estimates, field argument and adaptive choice remain mathematical proofs subject to review.

There is an immediate way to separate the actual pair if the numbering is known. Use any old position. Even with arbitrary signed renaming, one may enumerate candidate words from recognizable structure or otherwise read the clauses. The analysis has placed no bound on how hard it is to find a real separating position by such means. It shows why a selector that **requires** the listed certification can pay for many calculations, even sharing their local exclusions, and still have to take fair parity. A direct computation from a structure present on every exactly-two input, or a different way of verifying the gain, remains necessary for this approach to BIAS.
