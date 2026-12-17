# Which old objectives can optimize without a feasible address?

December 17, 2026. BIAS, family 947, r1876. Working proof.

Rank invariance does not imply that maximizing a given linear function will give the same answer. In fact, if one guesses the old word correctly one can maximize the number of agreements with it. Achieving full agreement then requires the true aggregate, already at a small moment order. Each old bit is forced at full agreement, so copying and XORs with fixed inputs determine every measured bit.

Here is an exact obstruction for dense prices. Consider maximizing a linear objective with independent fair signs on all the old bits. On a family containing any prescribed smaller unique formula, with overwhelming probability the **entire optimal face projected onto the smaller problem and its measured prefixes** is the same at every proposal. The conclusion survives adaptive changes of a small positive fraction of the prices. We will give the precise, stronger deterministic test of the prices. A test using an objective chosen to violate it remains a genuine alternative.

## Setup

Use the [ordinary real positive moment test](changing-the-address-without-changing-the-rank-of-the-full-moment-test.md#the-trial-and-its-degrees) on the [genuine pair](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with $`c=1`$. In particular there are $n$ old bits and $`R=26k(s+2)`$ raw rows on them. Use signs for the moment degree and use either signs or ordinary bits to write polynomials. Require every clause pattern to vanish with all multipliers in the test budget, and include the intended short relations before padding. One may read these relations on the signed clauses by summing complete paddings. All proper paddings are retained as well. Use fixed initial pads and choose measurement copies independent of the ignored bit at zero coefficients. Set the guard to zero or remove the private contradiction with its unused names and the markers zero. We can use both endpoint displays sharing the source.

Use this order for the old positions.

1. Start with fixed pads. Then use $`N=3\lfloor n/16500\rfloor`$ letters of the [bounded-degree order-29 planting](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md#a-bounded-degree-source-with-a-unique-old-word), with $`55N`$ bits. Denote by $a$ the indicator that the first letter is its planted value. Include implications from $a$ fixing **all** planted bits to their true values. These implications are redundant for actual solutions. Call this first part, including the pads and its raw measurement prefixes, $A$.
2. Place a band of $`M=\lfloor n/6\rfloor`$ adjacent pairs of equal bits. Call their common values $`u_i`$. Impose $`a=1\Rightarrow u_i=0`$.
3. Place any proper unique formula on up to $`\lfloor n/5\rfloor`$ bits, disjoint from the preceding names. Call its part $H$. Include in $H$ every raw prefix from the incoming boundary to the outgoing one, both inclusive. Use at least one position and the same fixed pads for short clauses.
4. Place a second band of $M$ more pairs as in step 2. Use the same notation on the disjoint index sets of the bands.

Use all remaining old positions as the initial fixed pads. There is a unique old word. In particular every genuine word has $`a=1`$. The implications do give the value on the planted part publicly. They give no answers on $H$.

Let $D$ be any integer between three and $`\delta n/\log(R+2)`$ for a sufficiently small absolute constant $`\delta`$. Use order $D$ with moments through $`2D`$. Cut out both bands, **retaining their incoming and outgoing boundaries** with the adjacent parts. Drop the later computation and aggregate requirements for now. The part $A$ starts with the actual constants. Its raw outputs are free of further requirements. The part $H$ has unconstrained incoming signs and imposes only its old formula and its measurement updates. The incoming boundary is the last written prefix of the first band. Thus the two cut systems use separate names. Padding can be removed here since we include the short relations and use fixed pads.

Write $U$ for any real polynomial objective on $A$ and $V$ for one on $H$, of degree at most $`2D`$. Write $`U_0`$ for the maximum expectation of $U$ in the cut test on $A$ with the pin $`a=0`$. Write $`V_*`$ for the maximum on the cut test on $H$. They are attained when feasible, since the tests are closed with every moment bounded by one by positivity on squares. Give the two copies of bit $i$ real prices with sum $`c_i`$. Define
```math
                       C=\sum_i \max(0,c_i).
```
On $A$ write $e$ for the true values of its bits and prefixes. The first price condition is
```math
                            U(e)\lt U_0+C .                          \qquad (1)
```
The second concerns the set of **ties**, the pairs with $`c_i=0`$, and is given below.

## Supplying the cut tables

With probability $`1-\exp(-\Omega(n))`$ over the independent measurement rows, $`U_0`$ is defined for every such $D$. To see this, use the [local conditional construction](changing-the-address-without-changing-the-rank-of-the-full-moment-test.md#an-operation-with-two-boundary-signs-per-raw-row) for $A$. Force a center at the first site and give it a digit different from the planted one, with no increment there. Contract all its neighbor pairs with sums giving translated digit zero in the incident rows. This is allowed by the [two-threshold count](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#two-closure-thresholds). For the remaining centers exclude the ball of radius 200 before the independent mark procedure. This costs a bounded number of available sites. Every sufficiently long support still has a linear number of separated trials. The count of parities and adjustments and the closure calculation are unchanged, decreasing $`\delta`$ if needed. Thus we can prescribe the incoming constants and any outgoing vector, meet every local clause through order $D$ and have $`a=0`$ identically. The extra implications are automatic. Fixed pads are supplied by their assignments. The cut test on $H$ is feasible by its true solution.

We need a second consequence of that construction. In a band fix the bits with $`c_i\ne0`$ to their best values, one for positive price and zero for negative. Regard the tied common values as private fair bits before prescribing the changes of the $R$ rows. Strip off the incoming signs when computing internal prefixes of that band. A **mask** is the vector of coefficients on the tied bits in a binary sum. Require the following in each band for every parity of at most $`2D`$ internal names, including the old bits.

> If an adjustment by the total changes of a set of rows leaves zero mask, then the parity used an internal prefix in every adjusted row. (2)

This is a test on the actual columns and positions. In particular the changes have row rank $R$ on the ties by the empty parity. For any boundary signs take the uniform law on tied bits with the prescribed changes. Every update including the last one now holds. There are no quotient letters to average in this case.

Condition (2) is exactly the unused-row requirement for the [coherent phase argument](changing-the-address-without-changing-the-rank-of-the-full-moment-test.md#coherent-phases-at-no-extra-degree). It gives a positive operation eliminating the band with no increase of degree, even for outside tables which need not give an ordinary law on all the boundary signs. The cost is zero boundary signs on an unused row, one on a row used once, and at most two otherwise. In particular this supplies all the prescribed best values. The clauses $`a=1\Rightarrow u_i=0`$ hold in the extension of a table with the actual pin $`a=0`$. After averaging an offending pattern, the factor $a$ remains and the other factors have degree at most $`2D-1`$.

## No degree lost at the clamp

Let $P$ be any feasible full table at a proposal and put $`p=P(a)`$. The event $`a=1`$ fixes every bit and raw prefix in $A$ to $e$. This assertion holds in the low-order moments. First use the implications, then propagate along the chains. For a gate with its inputs fixed under $`a=1`$, the forbidden sign of its output has zero mass there by the joint local probabilities. At order three one can use the truth-table equations times $a$ for forbidden triples. To avoid assuming positivity on four-bit events at order three, here are the details.

If $x$ is a bit fixed under $`a=1`$, then $`a(x-e_x)`$ has zero squared norm. Multiplication by a sign monomial preserves the square as long as the resulting degree fits on one side. By Cauchy–Schwarz,
```math
               P(a(x-e_x)g)=0\qquad(\deg g\le 2D-2).
```
Indeed split each monomial of $g$ into factors of degrees at most $`D-2`$ and $D$. Thus in the expectation of the sum of the gate violations times $a$ one may replace the inputs by their required values. The remaining violation is exactly a wrong output under $`a=1`$. The same reasoning starts with the constants and uses only the short relations. It proves by telescoping on products that
```math
                   P(af)=p f(e) \qquad(\deg f\le 2D-1)
```
on $A$.

Subtract $p$ times point evaluation at $e$ from the marginal on $A$. This kills every required product of the new zero pin with its multipliers. It respects all the cut equations, since $e$ is itself a cut solution. For every polynomial $f$ of degree at most $D$,
```math
                        P(f^2)-p f(e)^2=P((f-a f(e))^2)\ge0.        \qquad (3)
```
The new mass is $`1-p`$. If positive, normalize to obtain a feasible table with the pin. If zero, the entire difference vanishes since every sign monomial through degree $D$ then has zero squared norm. This argument avoids conditioning an table of order $D$ on an arbitrary bit and assuming the full order survives.

In the bands equality of the copies and the clamping implications give $`0\le P(u_i)\le1-p`$. Consequently
```math
 \begin{aligned}
      P(U)&\le(1-p)U_0+pU(e),\\[0pt]
      P(V)&\le V_*,\\[0pt]
      \sum_i c_i P(u_i)&\le(1-p)C .
 \end{aligned}                                                       \qquad (4)
```

[TheCostOfLeavingAnActivationPositive.lean](../lean/TheCostOfLeavingAnActivationPositive.lean) at `7d669ba4d` checks the zero-norm multiplier argument, (3) and the sharp equality case of (4) given (1). It uses Lean 4.19 with trust zero and standard axioms. The interpretation of the clamp, gates and free bands is mathematical.

## The whole projected optimal face

Assume (1) and (2). The maximum of
```math
                              U+V+\sum_i c_i u_i
```
is exactly $`U_0+V_*+C`$. Moreover the restrictions of the optimal tables to **all** moments on $`A,H`$ together are precisely the following set.

* Use any joint table of order $D$ on the two cut systems with the pin $`a=0`$.
* Require its two objective expectations to be $`U_0,V_*`$.

The set is nonempty. Take a product of two optimizers. Positivity follows by restricting the tensor product Gram to the columns of total degree at most $D$. Cut equations with mixed multipliers hold by factoring. Any such joint table can be extended. Fix any terminal raw vector with the proposed aggregate, and all partial sums and later positions accordingly. Supply each band using its operation from (2), leaving both boundaries unchanged. The [positive contraction](changing-the-address-without-changing-the-rank-of-the-full-moment-test.md#positive-projections-on-the-full-print) on the outside variables preserves every cut moment and the order. Applied twice it gives a full feasible table. It realizes the two maxima and every best untied price. Conversely (1) and (4) force $`p=0`$ at any optimizer. A zero-mass bit is a genuine zero pin through order $D$ by the same zero-norm argument with degrees $`D-1,D`$. All three inequalities in (4) must be equalities. Restriction now gives precisely the stated set.

This last assertion allows arbitrary follow-up optimization even of correlations between $A$ and $H$ on this projected face. Its entire domain is independent of the proposed measurement answers. We do not assert that a chosen full optimizer, including its boundary-to-terminal transport inside the bands, stays the same.

## Prices after reading the print

Here are sufficient quantitative conditions. Draw independent fair signs for the two bit prices at each pair, in bit coordinates. Complementing a literal simply reverses its price and adds a constant. In each band there are at least $`M/5`$ positive-price pairs and $`M/3`$ tied pairs except with probability $`\exp(-\Omega(n))`$.

For the initial tied sets strengthen (2) to require at least $`M/20`$ surviving tied bits in the mask of any indicated sum using an omitted row. Fix the choices of positions and adjustment first. Conditional on the tied sets and all other rows, the omitted row contributes a fresh fair bit on every tie by taking the XOR of its two independent coefficients there. The probability of fewer than $`M/20`$ hits is exponentially small. Use the [same subset count](changing-the-address-without-changing-the-rank-of-the-full-moment-test.md#two-simultaneous-requirements) for $`2D`$ positions and $`2^R`$ adjustments, taking $`\delta`$ small. This proves the strengthened property except on $`\exp(-\Omega(n))`$ of the joint draws.

Now allow arbitrary changes of the prices on up to $`M/40`$ pairs in **each** band. Even changes made after reading all clauses and masks leave (2) intact and at least $`M/5-M/40`$ of the original positive pairs per band untouched. Thus $`C\ge7M/10`$. Taking ordinary bit prices of magnitude at most one on the planted old bits guarantees (1), since the possible difference there is at most $`55N`$. Fixed pads add a constant. The objective on $H$ can be arbitrary, since the same maximum occurs on both sides. More generally use any $U$ meeting (1), including terms involving the actual early prefixes. This proves the assertion for a random dense bit objective and the stated adaptive changes.

The failure bound also permits public dependence in the original draw of the signs. If for every fixed print the probability of each of the $`2^{4M}`$ band sign vectors is at most $`2^{-4M+\epsilon n}`$ for sufficiently small constant $`\epsilon\gt0`$, multiply the joint exceptional bound by $`2^{\epsilon n}`$. A polynomial number of adaptively chosen trials works under the same conditional bound on their fresh sign draws by couplings and a union bound. There is no need for the individual prices to be hidden after they are chosen.

For the [signed difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), use the same coins and print. Allow dependence on the proposal only through these optimum and projected-face answers. The responses then agree at every proposal outside the exceptional event. The signed difference in absolute value is $`\exp(-\Omega(n))`$ or smaller for bounded scores in $`[-1,1]`$, including after the constant-probability genuine promise. As elsewhere, probing a gate fixed directly by the proposal is a different operation.

**Limit.** One could put all weight on $a$ instead. With $H$ fixed by pins, achieving expectation one for $a$ forces all old bits and hence the true aggregate by the same local propagation. This deliberate price gives different answers. The example identifies a class of dense optimizations which do not supply the desired uniform guarantee. It gives no lower bound against a procedure free to change the prices arbitrarily or to search for the old solution.
