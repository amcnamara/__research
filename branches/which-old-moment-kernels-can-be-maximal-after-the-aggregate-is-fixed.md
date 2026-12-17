# Which old moment kernels can be maximal after the aggregate is fixed?

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [common probabilities](when-prefix-probabilities-agree-across-the-actual-address-trials.md) show that a choice of real tables can hide the proposal. An optimization might insist on **maximum rank** before reading a table. On the same unique planted inputs we can identify the entire maximum-rank kernel on old polynomials. It is the same at every address. Moreover we can identify all low-degree old equations left by the full proof rules over the reals and in every odd characteristic.

Use the actual signed files with the common guard zero, or remove its private contradiction and fix the markers zero. Take the [adaptive rules and simultaneous tables](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#the-proof-and-its-budget), with
```math
 K=\lfloor N^{1/25}\rfloor,\quad e=\lfloor N^{29/100}\rfloor,\quad
 d=\lfloor N^{7/20}\rfloor,\qquad b=\lfloor e/2000\rfloor .
```
Let $f$ be **any** polynomial of degree at most $b$ on the original $n$ old bit positions, including their encoding and pad positions. Its coefficients may depend on the whole input. We compare line spaces in the same coordinates. At the empty history the following tests are equivalent over the reals.

1. $`f=0`$ is derivable under the proposal.
2. Every feasible real table after closure gives $`P(f^2)=0`$.
3. The component vector defined below is zero, computed on the old letters **without any measurement answers or gates**.

For the equivalence between 1 and 3 one may instead use any field of characteristic zero, any odd characteristic field, or any odd modulus. Every proof can still use the binary field, all other moduli and the matched-table steps. The output restriction is essential. Over the binary field one can already derive the linear equations specifying the aggregate sums on the old bits. These equations can change when the proposal changes.

The exceptional probability in the genuine draw is $`2^{-\Omega(N)}`$. It suffices that every nonzero sum of the $R$ raw outputs has support on at least $`N/4`$ physical letters. This is the [same tail bound](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#the-difference-on-the-two-displays) and it works simultaneously for all allowed affine intermediates. Use either supplied endpoint, or both together on the same old bits.

## The old vector

Use the [order-29 planted triples](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#the-planted-incidence-structure), allowing translated sums zero through seven. Write $h$ for the expansion horizon. Recall that $`20|V(J)|\gt39|J|`$ for every nonempty set $J$ of at most $h$ rows. Each old bit is a function of one letter or a pad. For every set $S$ of at most $b$ letters take the inclusion-maximal minimizer $F$ of
```math
                  4|V(F)\setminus S|-7|F|,\qquad |F|\le h .
```
Call $`S\cup V(F)`$ and all intersections of nonempty families of these sets coarse closed sets. A minimizer has at most $`5b`$ rows and its closure at most $`10b`$ letters by comparison with the empty set. Take the union of two minimizers and use submodularity to see uniqueness of the largest one. As in the [two-set extension argument](one-false-pin-for-local-real-and-dynamic-field-tests.md#closed-sets-and-two-way-elimination), for any such closed $G$ and any nonempty set $J$ of at most $`h/2`$ rows outside $`E(G)`$, the rows entirely in $G$, we have
```math
                           4|V(J)\setminus G|\gt7|J|.              \qquad (1)
```
For an intersection, split the rows by the first generator omitting them. The fresh letters counted at that generator are unavailable to any later part. In particular the two-set elimination proof with threshold $`3/2`$ works here as well.

On each such domain take all functions on its legal assignments, with the [closed component maps](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#what-a-low-degree-zero-means). Use uniform singleton weights and the uniform law on legal records of each triple for positive maps. For integral maps use alternating singleton signs and the integer cube adjustment, now eliminating sums from 28 down through eight. Both choices have product pair marginals. Decompose a function into one component per closed subset by projecting and subtracting lifts from proper subsets. Lifting into a larger closed domain does not change its vector. A component indexed by $G$ projects to zero on every proper closed subset of $G$.

Apply this separately to the terms of $f$, with their encoded values, and sum the resulting vectors. Write $`f_G`$ for the component at $G$. We may use the integral maps in every ring. The zero test is independent of this choice whenever both systems of maps exist, by reapplying the maps to the lifted components. For the usual role of local orthogonality in proving positivity compare [Kothari, Mori, O'Donnell and Witmer, Theorem 6.1 and Section 6.2](https://arxiv.org/pdf/1701.04521#page=24). Here we need to preserve the nonzero components simultaneously with all the imposed long affine rows.

If the vector vanishes the proof can derive the line. Each term equals the sum of its components on the legal domain of its own closure. Express these functions by local indicator tables, using one fixed extension of each component function to the entire corresponding alphabet, zero off its legal domain. The equality follows locally from the printed clauses on at most $`55\cdot 10b+O(1)`$ names. Sum the equalities. Equal component indices now cancel identically. This proof is available in the original coordinates even with all added names. The implication from 1 to 2 follows by applying the real table equations with multipliers. It remains to keep **every nonzero component detectable**.


## Two closure thresholds

We add more bases to the [simultaneous induction](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#one-induction-on-all-histories). In each new one take $Y$ to consist just of the raw outputs, with any compatible answer. Nothing is held. Choose centers as in the [private construction](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#making-many-private-changes-at-once) at mutual distance at least 200 in the graph joining sites in a common row. At each center choose a base value and allow an independent private bit increment. On each row meeting that center contract the two other sites into one letter by fixing their sum so that the translated row total before the increment is zero. The pairs are disjoint by the spacing and girth. A private bit of one gives translated sum one, also allowed.

Write $C$ for the centers and $`\pi`$ for the quotient map on noncenters. Remove the rows meeting $C$ and use the quotient alphabet on the surviving rows. Use **all eight** allowed sums there, since no surviving row directly meets a center. In fact the proof below allows any prescribed pair sums for which the removed rows hold at both allowed center values. It permits centers with just one value as well. Require the same mask bounds on the centers that allow both values. Signed occurrences of quotient variables in rows merely relabel the sites in the triple tables. The positive and integral extension calculations still apply. All the proof rules used in the base argument work for this alphabet. In particular the integer table with the smaller support zero through four is still available if needed for a singleton specialization.

For an old coarse closed $G$, put $`G'=\pi(G\setminus C)`$. We claim $G'$ is closed for the **fine** threshold $`3/2`$ on the quotient. Moreover its internal rows are exactly the surviving rows internal to $G$.

To see this, take a nonempty set of $j$ surviving rows originally outside $`E(G)`$, with $`j\le h/32`$. Adjoin each lost row whose pair has both members among the vertices of these rows or in $G$, with at least one member among their vertices outside $G$. Let $r$ be the number adjoined. Thus $`r\le3j`$. Work on each connected component of this enlarged system on the **original** sites, using $j,r$ for the counts in that component. Each component has a surviving row. Let $c$ count its distinct centers outside $G$. Let $w$ count its fresh quotient sites outside $G'$. The original fresh count is exactly $`w+r+c`$. Each contracted pair counted here either loses one of two fresh sites or pairs one fresh site with an old site. Other pairs cause no loss. The adjoined rows are all outside $`E(G)`$. By (1),
```math
                4w-6j\gt j+3r-4c\ge0.                              \qquad (2)
```
Indeed if $`c\le1`$ use $`j\ge1`$ and $`r\ge c`$. Otherwise $`50c\le j+r`$ by the spanning-tree walk between centers. Different components cannot share a fresh quotient site, since a pair identifying two fresh sites would have joined the components. Sum (2).

This excludes any additional internal row. It gives strictly positive fine cost outside $G'$, so closing $G'$ adds nothing. The horizon is sufficient since $`10b=o(h)`$. The [fine decomposition](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#making-many-private-changes-at-once) still has the required expansion and girth. In particular the argument applies also to the empty domain. This proof of preservation uses both the strict coarse threshold and the spacing. Mere nonincrease of the number of vertices would not imply it.

## Recovering the maximum component

For each old coarse closed set $H$ include a base in which no center is in $H$ or adjacent to it. Use the [mask bounds for the matched-table proof](what-the-positive-and-integer-address-tables-can-imply-together.md#simultaneously-testing-all-linear-conditions), strengthening the number of private bits seen by any nonempty sum of raw rows to more than $`20b`$. Such centers exist. Avoiding these sites discards $`O(b\log N)`$ from each support in the independent mark argument. Raw supports were at least $`N/4`$, and the general threshold for parities of proof names was $`T=\lfloor N^{11/20}\rfloor`$. Both counts still suffice for their original tail bounds. The choices can be made separately for each $H$.

Consider the zero character of the evaluation in one of these bases. On any one domain of at most $`10b`$ letters we may simply average over the private bits independently with equal weights **before** imposing $Y$. Indeed after prescribing the raw rows these private coordinates still have their full uniform marginal, for every formal assignment to quotient letters. Otherwise a nonzero sum of raw rows uses at most $`10b`$ private bits. This argument is valid over any ring where two is invertible. The result is a function on the image of the domain.

The zero-character vector of $f$ is therefore the sum of the fine vectors of the resulting functions from the individual $`f_G`$. For this step use the decomposition of each old term on its own closure. Legal assignments of the image of that closure, with any private bits, give legal assignments on the original closure by construction. Thus the equality to the component sum holds on the entire local domain. It then holds in the fine decomposition by lifting invariance.

Suppose a component of $f$ is nonzero. Choose $H$ maximal by inclusion among its nonzero indices, and take its avoiding base. The image of $H$ is an unchanged copy. Each of its sites has a unique preimage and
```math
                     G'\cap H'=\pi(G\cap H).
```
Project the putative zero sum of fine vectors onto $H'$. This projection takes each term through the intersection of its domain with $H'$ by two-way elimination. One can perform the operation on components separately by lifting to a fine closure of the two domains, well inside the range. For $`G=H`$ the result is $`f_H`$ itself. Every other nonzero summand is now a function on a **proper old closed subset** of $H$. Take the old component at $H$ again. The other terms disappear and $`f_H`$ remains, a contradiction.


## What the rank score can read

Over each odd modulus and the indicated fields a proved equation must have zero character vector in every base, by [the signed lattice test](what-the-positive-and-integer-address-tables-can-imply-together.md#simultaneously-testing-all-linear-conditions). The new bases merely enlarge that induction, keeping all the dedicated witnesses of live paths. Their local and unrestricted quadratic verifications are unchanged. The argument just given shows that the old vector must vanish.

Over the reals give every base a positive rational mixture weight. The conditional and signed matching argument still applies. If $`P(f^2)=0`$ at this root then in each base the squared norm vanishes, forcing zero for **all** its character vectors by the positive calculation. Hence the old vector vanishes. This single root realizes the stated kernel for all $f$ at once. To retain also the numerical agreement of [the earlier result](when-prefix-probabilities-agree-across-the-actual-address-trials.md#keep-every-successful-choice), include each new base with all compatible raw answers uniformly, using positive common weights of odd denominator on the groups. Its sign computation uses only the same mask and support estimates. The denominator upper bound there uses odd denominators for row weights. For that extra bound at the new bases, choose positive row weights by first choosing a translated sum out of eight with positive weights of odd denominator adding to one, then a uniform ordered pair of digits. All pair marginals remain uniform. The component zero test is unchanged.

For any list of old polynomials of degree at most $b$, form its real Gram matrix in a feasible table. Its kernel always contains the old zero-vector relations on that list. One table attains exactly these relations **for every list**, so the maximum rank on each list is precisely the dimension of the span of its old vectors. Consequently even the root table chosen to maximize rank on the **whole** old polynomial space has the same restricted kernels on all its subspaces. Indeed for a positive form a zero of the restricted quadratic form is in the kernel of the full form.

### Maximizing over the entire print

The old kernel conclusion holds even if one maximizes rank of the root on **all** names. To prove this, combine any other feasible positive root $Q$ with the constructed root $P$ using equal weights. We must find new signed matches. Every history live under $Q$ is live under $P$, by the direct exclusions. At a history live only under $P$, retain its signed match. Where both give positive mass, the new real conditional is a positive mixture of $`Q_H`$ and $`P_H`$, though generally with unequal weights. Its kernel is the intersection and its support the union.

Let $Z$ be the signed match for $`Q_H`$. Use
```math
                              Z+a(P_H-Z)
```
with $a$ a sufficiently divisible positive integer. The [fixed denominator argument](what-the-positive-and-integer-address-tables-can-imply-together.md#matching-the-positive-kernel) for the constructed $`P_H`$ clears all required congruences and makes this integral. It uses the base invariant for $`P_H`$ and that $Z$ already satisfies the lines, without requiring $Z$ itself to be from our lattice. Both terms annihilate the exact required lines. For the finitely many tested events a nonzero mass in either table remains nonzero except at finitely many $a$.

For the kernel consider the two symmetric forms $z,p$ of $`Z,P_H`$. If two different parameters give additional null vectors $x,y$ outside the common kernel, then
```math
              z(x,y)+a(p(x,y)-z(x,y))=0
```
holds with both parameters by symmetry. Hence $`z(x,y)=p(x,y)=0`$. Apart from parameter one, each such null vector has positive squared norm in $p$, since a null vector of $p$ would be in both kernels. Their images modulo the kernel of $p$ are therefore nonzero and pairwise orthogonal. Only finitely many parameters are bad. Equivalently, the complex form $`z+\mathrm{i}p`$ has exactly the complexified common kernel. Separate real and imaginary parts and use positivity of $p$.

Thus we obtain a feasible package with the combined root. If $Q$ already maximized its full rank, this operation cannot remove any of its null vectors. Every old null vector for $Q$ is then one for $P$, giving exactly the stated kernel. The same conclusion follows when maximizing the root rank only through degree $e$, since the same combination works there. This says which old null vectors remain. It does not equate the full ranks or identify all the entries of rank optimizers.

[CombiningTwoSignedKernelTests.lean](../lean/CombiningTwoSignedKernelTests.lean) at `ed0739ab1` checks both cancellations at trust zero in Lean 4.19 with the standard axioms.

[RecoveringTheOldMomentKernel.lean](../lean/RecoveringTheOldMomentKernel.lean) at `37be5c402` checks the size bound, (2) from the counts, the intersection identity and maximal-index recovery from the stated projections. Lean 4.19 at trust zero used only standard axioms. The incidence counts, component argument, base construction and proof transfer are mathematical arguments here.

On the [matched comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), a bounded score using the proposal only through such closed old line spaces and maximal ranks and kernels on old lists thus has $`|\Delta|\le 2^{-\Omega(N)}`$. This includes adaptive selection of lists by the same rule using previous answers, holding the print and coins fixed. The rank of one algorithm's returned table, the coefficients of a selected equation and other optimizations need separate analysis. Neither unrestricted readers nor the class comparison have been settled.
