# When prefix probabilities agree across the actual address trials

December 17, 2026. BIAS, family 947, r1876. Working proof.

On the [unique planted inputs](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#the-planted-incidence-structure), the [test with adaptive questions](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md) leaves the same histories at every proposed address when the observations miss enough of the measurement rows. Can the test still force different **probabilities** on those histories?

**There are simultaneous feasible tables with exactly the same probabilities**, including ordinary conditional probabilities. All the signed integer tables can match each other on the same observations modulo any prescribed odd number, however large. They cannot do this modulo two even on certain single positions. The real tables have a sharp denominator cost. Agreement on the indicated observations forces a large rank, and bounds the weight that even the true old word can have in a common choice of the tables.

Here and below a table is a collection of bounded-degree moments. A probability refers to the mass of a small Boolean event. There is no probability distribution on full solutions at a false proposal.

## Observations on the printed input

Use the same $N$ letters on $`n=\lfloor 2^k/k^3\rfloor`$ old bits, remaining pads fixed, and the [actual measurement chains](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). The guard is zero. Alternatively remove its private contradiction and keep the markers zero. There are $`R=26k(s+2)`$ raw affine chains, $`s+2`$ per aggregate. Prescribe the aggregate vector $z$ and the corresponding later values at either endpoint, or impose the two displays together on the same old bits. Use arbitrary literal signs and permutations. All comparisons vary the proposal at the same print.

Use the entire conditional proof and matched-table test, with the [same budgets and rules](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#the-proof-and-its-budget):
```math
 K=\lfloor N^{1/25}\rfloor,\qquad e=\lfloor N^{29/100}\rfloor,\qquad
 d=\lfloor N^{7/20}\rfloor,\qquad T=\lfloor N^{11/20}\rfloor .
```
The intermediate affine definitions and parity decision trees are fixed across the comparison. They can be chosen from the print. Use at most $`2^K`$ names including the signed print. Only the **observations** to be compared will have a further restriction. Proofs can read every position and run arbitrarily many rounds.

Write $A$ for the vector of aggregate functions on the old bits with zero markers. Support counts letters on which a function has a nonconstant contribution before any substitution of virtual letters. Call a collection of affine readings protected when their expressions as functions of old bits are fixed across proposals and, for every sum $p$ of them, including zero,
```math
            |\mathrm{supp}(p+\beta^T A)|\ge N^{3/5}
                       \quad\text{for every }\beta\ne0 .             \qquad (1)
```
Use primitive readings in the vocabulary. For a joint observation on trees expand each requested outcome into its primitive paths. Require (1) for each combined path. For a conditional observation require (1) on each path including the conditioning history. We can also compare one character on many primitive names directly, checking (1) only for the character and zero. Use at most $`\lfloor e/2\rfloor`$ named positions in a table event, plus the conditioning history at its own cost. Direct character expectations can use up to $e$ primitive positions. The tree expansion fits the larger primitive budget since $`4K(e+2K+1)\lt d`$.

For old positions and raw prefixes, leave one entire chain of each aggregate untouched on a combined path. Then (1) holds simultaneously except with probability $`2^{-\Omega(N)}`$. First fix the unsigned positions, their subset, and $`\beta`$. At each letter the change between digits zero and one in an untouched contributing chain is an independent fair bit even after fixing the other chains. Sum the tail bound over $`2^{O(d\log n+k)}`$ choices. This covers choices made after the draw. More generally the [marking argument](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#pricing-a-prefix-on-the-print) works with $`N^{2/3}`$ marked bit positions here, with failure $`2^{-\Omega(N^{2/3})}`$. Each marked position contributes an independent fair coefficient to the corresponding old bit. Select one such bit on each touched letter and a pair of digits changing it, before the draw. The other coefficients are independent of the selected ones. Marks count only the $`55N`$ letter bits.

## Keep every successful choice

Use the [induction on histories](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#one-induction-on-all-histories) with more base constructions. It needs a dedicated one for each live history and positive weight on **each** construction used. Neither uniqueness nor equal weights are needed. In particular zero squared norm in a mixture still implies zero squared norm in each summand.

Take every list of at most $K$ primitive questions, whether or not a particular tree will ask them together. Form $Y$ from the raw outputs and that list. For each list take the [held set](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#a-small-test-before-the-private-changes) $U$ and **every** legal assignment on $U$. A list and such an assignment form a group of constructions. Choices of $U$ depend only on the contributions on the old letters. Constants in affine definitions can depend on $z$. Thus the groups are the same at every proposal. The empty list has a group by the genuine old word.

For one group use common contractions, centers, base letters and private bits across all proposals and answers. Recall the following properties of the [private changes](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#which-long-parities-retain-a-private-bit), with the [strengthened choices](what-the-positive-and-integer-address-tables-can-imply-together.md#simultaneously-testing-all-linear-conditions).

* $`|U|=O((K+R)N^{1/5})`$. For each formal vector $X$ of the remaining letters, varying the private bits $r$ fills precisely the affine space in the held-set test for $Y$. This space depends only on the held assignment and the affine constants. Each value in it has the same number of preimages.
* Every sum of up to $`10d`$ named bits adjusted by any combination of $Y$ with zero resulting mask on $r$ has support at most $T$ outside $U$. This includes adjustments by aggregate combinations. Every combination of $Y$ nonconstant off $U$ sees at least $`N^{3/20}`$ private bits. These requirements concern masks, so one choice works at every answer.
* In particular the aggregate map on $r$ is onto by (1) for zero. Every group therefore has answers at every proposal.

Give the groups common positive rational weights adding to one with an **odd** common denominator. This is possible for any finite nonempty number of groups. Inside a group at $z$ use all the base constructions prescribing values of $Y$ in its affine space with aggregate $z$, with uniform weight. This includes every required successful path, even those observing unprotected positions. Use each construction's positive table and signed lattice. The preceding induction gives a feasible positive root with its ordinary conditional tables at all live histories, through every repetition of the proof rules. The signed choices are considered below.


## Numerical agreement and its arithmetic limit

Inside a group take a sign $`(-1)^p`$ from (1). For fixed $X$, averaging it over $Y$ and then over its private preimages is the same as averaging over all $r$ with aggregate $z$. If its original private mask is outside the row span of the aggregate masks, this average is zero. If the private mask equals that of $`\beta^T A`$, then
```math
                  |\mathrm{supp}(p+\beta^T A)|\le T+|U|\lt N^{3/5}.
```
Consequently $`\beta=0`$. In this case the sign does not depend on $r$ at all, and is the same function of $X$ at every proposal.

This computation applies before projecting a function of $X$ to its empty component. Indeed for each fixed $Y$ the sign average is zero or a function on at most $T$ groups of formal letters, by the same mask property after subtracting a row of the span of $Y$. Projection is linear and independent of the presentation, so the cancellation also holds on the real tables. Expand a pattern in signs, then sum over paths. This proves simultaneous equality on all protected observations. Conditioning on a live protected history divides by the same positive number in every proposal.

For the signed tables fix an odd modulus $M$. We can include arbitrarily many moduli at once by taking their product for a finite list. Work at a protected live history $H$, possibly empty. Choose one primitive path giving $H$ and one group for its list in which the path succeeds. We can use that path and group throughout. The private image on the path and aggregates contains every change of aggregates with zero change on the path. Otherwise a linear combination of the path masks equals that of some nonzero aggregate combination, contrary to (1) and the private mask property.

Within this group average over compatible $Y$ as before, **now fixing the path as well as the aggregate**. Use the integral component maps of the [joint test](what-the-positive-and-integer-address-tables-can-imply-together.md#simultaneously-testing-all-linear-conditions). For each $Y$ average the integral evaluations $`\phi V_S`$ there, with $`\phi`$ taking the empty component and $S$ running over all constant sections of the remaining free bits. The average is precisely $`\phi U_0`$. The truncated representative at every nonzero label still changes sign under an appropriate constant shift, [exactly over the integers](why-higher-powers-of-two-still-lose-the-measured-address.md#one-record-for-every-power-of-two).

Thus this double average is a rational table, formed from a power of two $D$ of integral evaluations, with the same $D$ at every proposal. Its entries on jointly protected observations agree across proposals. Indeed the earlier sign computation now allows an additional sum of path readings in the mask relation. Condition (1) still excludes every nonzero aggregate combination, and the path readings have fixed answers. All the evaluations being averaged belong to the [conditional lattice](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#moving-the-mass-without-dividing-the-integers) at $H$. For a construction imposing that path, its own evaluations give mass one to $H$ and are unchanged by inserting $`I_H`$ in the localization formula.

Write $B_z$ for the **sum** of the $D$ evaluations and $W_z$ for one of them. Choose integers $b,c$ with $`M\mid b`$ and $`b+cD=1`$. The signed table
```math
                             bW_z+c B_z
```
lies in the same mass-one lattice and agrees modulo $M$ across proposals on the specified entries. Extrapolate toward the conditional real table as in the [kernel matching argument](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#preserving-the-ordinary-conditional-relation), taking its integer progression step divisible also by $M$. This makes the real and signed kernels and supports match and keeps the prescribed residues. The choices can be made separately at each history, using the original unperturbed real law. The proof of the induction uses other perturbations to test identities on **all** feasible packages. The present choice is one package meeting every resulting constraint.

In contrast, at two proposals differing on one aggregate, the signed tables cannot agree even modulo two on all the individual raw terminals of that aggregate. Each singleton observation is protected on the good event. But the signed tables obey the binary linear equations, including the XOR of those terminals with a fixed marker. Its right side changes. This detects a known distinction between proposals. It gives no criterion for deciding which is genuine.


## How much divisibility do the prefixes force?

For $`s+1\le h\le\lfloor e/4\rfloor`$ take the $`s+2`$ raw chains of one aggregate. Partition them into $`h+1`$ consecutive segments in total, at least one on each chain, with the counts as equal as possible. On each chain use lengths as equal as possible. Every segment contains at least $`N^{2/3}`$ encoding bits for large $N$. Its bit is the XOR of its two prefix endpoints, using the known initial constant at a chain start. There are $`h+1`$ noninitial endpoints. Their values and the segment bits determine each other bijectively.

Take two proposals opposite at that aggregate. **Any** pair of feasible positive tables agreeing on the protected observations has the following property. In either table, delete any one terminal endpoint from the $`h+1`$ endpoints. Every pattern on the remaining $h$ actual prefix positions has mass exactly $`2^{-h}`$.

Indeed the joint law on the endpoints is an ordinary probability table. The indicator squares fit and sum to one. Its segment parity equals the proposed aggregate up to the known initial constants. The terminal relation follows on the small set of terminals and aggregate gates, by local truth with the zero marker. Multiply its exclusions by the remaining indicators within budget. Every proper subset of segment bits is protected on the marking event. Against the selected aggregate leave out a whole segment. Against any combination using another aggregate we have a whole unused chain. Each segment parity and each joint pattern here is interpreted on the endpoints. We can compare its characters directly, even when the endpoint **set** contains every terminal.

Write $p,q$ for the laws on segment strings, on opposite parities. Equality of every deletion gives
```math
                  p(x)+p(x^i)=q(x)+q(x^i)
```
where superscript $i$ flips bit $i$. Thus $`p+q`$ is invariant along every cube edge. Its mass is two, forcing value $`2^{-h}`$ everywhere. The deleted terminal can be recovered by parity, proving the claim. This part works even for signed laws.

In particular a common denominator of the root probabilities on $h$ primitive positions must be divisible by $`2^h`$. The construction attains this **exact exponent of two** simultaneously for all such $h$. For fixed $Y$, a character average is zero or the empty component of a sign on at most $T$ groups. With the positive maps all the denominators there are odd. The singleton weights are $`1/29`$, and the legal row weights are $`1/(5\cdot29^2)`$. Averaging over $Y$ at a group still gives a character average with odd denominator. For each formal $X$, averaging over $r$ subject to the aggregate constraint gives zero or a single sign. In the latter case subtract the responsible aggregate combination to see that it uses at most $T$ groups, whether or not (1) holds. Group weights have odd denominator. Expanding any event on $h$ primitive names in signs costs only $`2^h`$. This upper bound concerns the unconditioned root and primitive names. It does not bound the odd part, the size of a conditional denominator or the cost of computing the entries.

There is a quantitative version of the deletion argument. Let $`\delta_i`$ be total variation between the two laws with segment $i$ omitted, and $`S_p,S_q`$ the support sizes of the two nonnegative laws. With base-two logarithms,
```math
                \sum_i\delta_i\ \ge
                       h-\tfrac12\log_2(S_p S_q).
```
Under the half mixture of the two laws, the expected absolute bias of bit $i$ given all the others equals $`\delta_i`$, by taking the two masses at each pair of endpoints of an edge. Its conditional entropy is at least $`1-\delta_i`$ by the two chords below the binary entropy curve. Sum these bounds and use conditioning and the chain rule. The joint entropy is at most $`1+\tfrac12\log_2(S_p S_q)`$ by revealing the parity first. The bound is sharp for abstract parity laws, uniform on the two parities of a subcube of positive dimension. We make no assertion that arbitrary such subcubes occur on the print.


## A large moment matrix even at the true address

Use a single chain of the selected aggregate. Take $`J=\lfloor N^{31/100}\rfloor`$ internal prefixes, spaced as equally as possible, including gaps at both ends. Let $`u=\lfloor e/8\rfloor`$. For every nonempty set of at most $`2u`$ of those prefixes, compare **two** signs, their product in sign coordinates and the same product times the sign of the terminal XOR of this aggregate. Both signs qualify for (1) on the marking event. For the second sign the adjustment by that aggregate cancels the terminal XOR, leaving a whole long interval of marked positions from the nonempty prefix product. For the first sign the other chains are unused. All other adjustments leave an untouched contributing chain.

Allow a difference of at most $`2\epsilon`$ in each sign expectation. Write $a,b$ for the expectations of the first sign at the two proposals. Then $`|a-b|\le2\epsilon`$ and $`|a+b|\le2\epsilon`$ by the opposite terminal values. The terminal equation can be multiplied by the product since its degree cost is $`2u+O(s)`$. Thus both expectations have magnitude at most $`2\epsilon`$.

Take all products of at most $u$ of the $J$ signs including the constant. Their Gram matrix $G$ has diagonal one and off-diagonal magnitude at most $`2\epsilon`$, by symmetric difference. This uses the character argument behind the [Rao bound in Alon, Proposition 2.2](https://www.cs.tau.ac.il/~nogaa/PDFS/ecm.pdf#page=10) directly on a truncated table. Put
```math
                 L=\sum_{i=0}^u {J\choose i}
                   \ge (J/u)^u=2^{\Omega(e\log N)} .
```
Exact agreement gives the identity matrix, and the matched signed table has the same rank on this span since its **full** moment kernel is the same and the positive matrix is definite on the span. For the signed table this last assertion is about rank of the map from the span to the full dual, without any definiteness assertion on the signed restriction.

Even at approximate agreement the positive matrix satisfies
```math
 \mathrm{rank}(G)\ge\frac{L}{1+4(L-1)\epsilon^2},\qquad
 G-\lambda vv^T\succeq0\ \Longrightarrow
                \lambda\le\frac{1+2(L-1)\epsilon}{L}
                            \quad(v\in\{-1,1\}^L).
```
For rank, use Cauchy–Schwarz on the nonzero eigenvalues with trace $L$ and sum of squares bounded by the entry bounds. For the second inequality test the remainder at $v$. Thus at exact agreement the mass of the genuine word that can be removed while preserving positivity is at most $`1/L`$. A point mass itself would have rank one on this span.

[ACommonLawOnThePrintedPrefixes.lean](../lean/ACommonLawOnThePrintedPrefixes.lean) at `6edc43f2e` checks the opposite parity argument with arbitrary integer numerators, divisibility and simultaneous residue lifting. [TestingAPointInACommonPrefixLaw.lean](../lean/TestingAPointInACommonPrefixLaw.lean) at `9a08de914` checks the opposite-sign comparison and point weight bound. Both used Lean 4.19 at trust zero with the standard axioms. The other estimates, the construction of the common laws and the application to printed clauses are mathematical arguments here.

## What the signed comparison permits

For a bounded score using the proposal only through protected numerical answers **forced on all feasible tables**, the simultaneous choice gives the same answers. This includes the specified odd residues for any fixed finite menu of odd moduli. On the untouched-chain observations the [signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) is therefore $`2^{-\Omega(N)}`$ in magnitude at most. On the marking condition above the corresponding bound is $`2^{-\Omega(N^{2/3})}`$. The same estimates apply with arbitrary public postprocessing and coins that stay fixed in the coupling. One can also phrase the conclusion as failure of separation required to hold for **every** legal choice of the tables. It does not say that a particular optimization of entries, or a rule for picking a table after reading the proposal, must give this common response. Direct computations on the old clauses remain outside the bound. No class comparison is resolved.
