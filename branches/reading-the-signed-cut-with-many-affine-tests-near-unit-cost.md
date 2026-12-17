# Reading the signed cut with many affine tests near unit cost

December 17, 2026. BIAS, family 947, r1880.

**Arbitrarily many polynomially bounded affine labels, each reading all the pins, are harmless to the signed estimate if each bit has an exact representation sufficiently close to unit price.** This applies even in successive layers of such gates. The critical excess above one for the degree argument is of order $`1/S`$, where $`S`$ counts the distinct labels per term. This scale is sharp already for diagonal determinants. It is a restriction on the representation of the reported bits. A general algorithm need not admit it.

## A test on the actual input

Use the [XOR of majorities source and paired calculation](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#the-old-source-and-access-test) at $`c=1`$, $`m=2^k`$. Keep the measurements on all old names, even the gates of the counters themselves. For each fixed choice of everything except the varying pin literals $`Y`$, include the whole reader tape among the fixed data. A reader gets the signed clauses in the original experiment. No majority answers, witness, distinguished address, or candidate change are supplied. The two scores use the same physical cut and charge failed trials as in the [transfer](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores).

Here is one sufficient restriction on that reader. One may represent each sign of its mask and fixed-length correction description by a circuit on $`Y`$ with the following gates. The representation can be different for every bit and every fixing including failures. There is no uniformity, shared support, bounded width or efficient synthesis required of these representations. As usual the reader itself must satisfy the time cap in the original problem.

* Each gate has any finite number of Boolean inputs and one Boolean output. Write $`g`$ for its output in signs on the full input cube of the gate. It has a representation by the real part of a finite complex linear combination of principal determinants and skew principal Pfaffians. Each index of a term is selected by a binary affine function of the gate inputs. Arbitrary order, repetitions, complemented tests, dimension and coefficients are allowed. Per term use at most $`S`$ distinct nonconstant labels, counting by linear part.
* Use the [singular value price](how-many-old-parities-can-select-a-minor-of-the-genuine-cut.md#when-many-tests-disagree). Multiply the absolute coefficient by the product of the singular values exceeding one for determinants, or its square root for Pfaffians. The sum over the gate is at most $`1+\epsilon`$. One may even approximate $`g`$ with uniform real error $`\lambda`$. Require
```math
                \epsilon+\lambda\le\frac{1}{3000(S+1)}.                \qquad (1)
```
* Assign this gate the integer $`b=\max(2,\lceil\log_2(S+1)\rceil)`$. Allow gates with different budgets. Along every path the product of the assigned integers must be at most $`D=\lfloor\sqrt\ell/8\rfloor`$, where $`\ell=\Theta(m/k^6)`$ is the odd majority block length. For example, with $`S`$ polynomial in $`m`$, depth $`\lfloor(1/2-\alpha)k/\log_2 k\rfloor`$ works for any fixed $`0\lt\alpha\lt1/2`$ and sufficiently large $`k`$. Each gate guarantee is on all inputs of the gate, including unused settings. An alternative single gate on $`Y`$ need only work throughout the specified input family.

Then with $`\Delta_Y`$ the signed difference of the genuine and matched substituted scores on a fixed pinning, one has
```math
               \mathbb E_Y |\Delta_Y| \le
                     2^{O_h(k)} (3/4)^{k^2/2}.                      \qquad (2)
```
The same holds with the gate condition instead on the [specified sparse dummy answers](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#implicit-evaluations-and-errors) with a shared tape. Any needed reporting status or fallback is included in the bit test or handled there by the stated fixed replacement. In particular these readers cannot cross the sufficient constant on every genuine pair. That would require $`|\Delta_Y|\ge m^{-1}`$ for every pinning.

The proof below gives exact binary degree at most $`b`$ for a gate. Indeed a gate satisfying (1) has degree strictly below
```math
             t=\max(3,1+\lceil\log_2(S+1)\rceil).
```
Substitution over the binary field multiplies the degree bound down the paths. This gives (2) by the cited calculation using [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, version 2, Theorem 1](https://arxiv.org/pdf/2609.28839v2#page=2). For the absolute value inside the average, orient the calculation by a sign depending on $`Y`$ before freezing the measured majority coefficients. This sign goes in the nuisance function independent of those coefficients. The same Cauchy step removes it. In particular the gate errors in (1) never have to be summed over gates, positions, correction choices or address proposals.

## Missing frequencies on one face

Compare [Mori, Theorem 1](https://arxiv.org/pdf/1803.09947#page=4) for exact periodic Fourier representations. I also used the [average-error comparison, Theorem 21](https://arxiv.org/pdf/2611.32163#page=16) from the recent work on torus approximation, found under periodic Fourier sparsity and nonadaptive measurements with linear side processing. It suggests testing one input distribution against varying supports of phase polynomials. Here the distribution can be uniform on one face witnessing high degree. The two costs that matter are a quantitative loss on *every* missing frequency and the passage from normalized, nondiagonal minors to those phases. Priority for this combination is open.

For any $`t\ge3`$ up to the binary degree, restrict to a $`t`$-face on which the output bit has odd weight. To find it, take $`t`$ variables from a highest monomial in the unique multilinear polynomial. Their joint coefficient is a nonzero polynomial on the remaining variables, so fix the latter to make it one. Summing the restricted polynomial modulo two over the face kills every proper submonomial. The sign $`g`$ on the face therefore has product minus one. Multiplying it by an arbitrary quadratic binary sign leaves that property intact.

Put $`r=2^t`$. Let $`u`$ be any product of unit complex functions on at most $`S`$ affine labels, allowing also a constant unit factor and a quadratic sign. Its mean loss on this face satisfies
```math
       1-\mathop{\rm Re}\mathbb E\bar g u
                 \ \ge\ \frac{2(r-S-1)_+}{r^2}.                    \qquad (3)
```
Indeed absorb the quadratic into $`g`$. Write the remaining phase as $`\exp(i\pi x)`$ with real $`x`$ a sum of unary functions, by choosing arguments separately. Its Walsh support is contained in the constant plus the nonconstant labels. At every point choose an integer $`z`$ of the parity of the adjusted target bit making $`|x-z|\le1`$. Each signed Walsh sum of $`z`$ is odd, even after this choice of lifts. So at each missing frequency the unnormalized coefficient of $`x-z`$ has absolute value at least one. Orthogonality gives
```math
           r^2\mathbb E(x-z)^2 \ \ge\ (r-S-1)_+ .
```
Now $`1-\cos(\pi a)\ge2a^2`$ on $`[-1,1]`$, proving (3).

[MissingPhase.missing](../lean/ChargingMissingPhaseLabels.lean) verifies the signed integer and squared error implication for any finite sign matrix with the required orthogonal columns. Run Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and the pinned mathlib paths. The printed axioms were `propext`, `Classical.choice` and `Quot.sound`. The remaining argument here is written.

## A nearly optimal minor

Divide a term by its price, absorbing its unit scalar in the value. By the cited normalization it is a selected minor of a contraction $`A`$, up to constant phase. The added indices are always selected. Write $`H`$ for this normalized value on the face and $`\delta=1-\mathop{\rm Re}\mathbb E\bar g H`$. I claim
```math
                  \delta\ \ge\ \frac{(r-S-1)_+}{129r^2}.              \qquad (4)
```
This is immediate if $`\delta\ge1/256`$ since $`r\ge8`$. Otherwise group the indices according to equality of selection functions **on the face**, keeping complements distinct. Let $`T`$ be the sum of squared entry moduli between different groups. The corresponding sum $`W`$ on entries whose endpoints actually disagree has mean at least $`T/2`$. The [two-direction loss](how-many-old-parities-can-select-a-minor-of-the-genuine-cut.md#when-many-tests-disagree) gives $`|H|\le e^{-W/8}`$. Use the chord of the concave function $`1-e^{-x/8}`$ on $`[0,T]`$ to get
```math
            (1-e^{-T/8})/2\le\delta,\qquad T\le32\delta\lt 1/8 .
```
For a Pfaffian, every ever-selected group must have even order. An odd group has a singular diagonal block. Whenever it is selected, the sum of squared singular deficits of the selected matrix, meaning $`\sum_j(1-\sigma_j^2)`$, is at least $`1-T`$. This follows by summing squared entries within groups and adding at most $`T`$. Then $`|H|\le e^{-(1-T)/4}`$ on at least half the face, contrary to the bound on $`\delta`$.

Set cross entries to zero. This changes the normalized value pointwise by at most $`4T`$. To see this, replace those entries instead by $`w`$ times themselves. The resulting determinant or Pfaffian on each selection is a polynomial in $`w`$ with no linear term. A permutation cannot have exactly one cross edge. Nor can a matching between groups of even order. For $`T\gt0`$ on $`|w|=1/\sqrt T`$ the selected matrix has squared Frobenius norm at most its order plus one. Thus the polynomial has modulus at most $`e^{1/2}`$ there by $`\log s\le(s^2-1)/2`$ on positive singular values. Cauchy's coefficient bound summed from degree two gives at most $`e^{1/2}T/(1-\sqrt T)\le4T`$ for the change from zero to one. At $`T=0`$ nothing changes.

The block diagonal value is a product of unary functions of modulus at most one, up to a binary quadratic sign for the permutation into grouped order. Indeed each inversion contributes the product of two affine selection bits. Replace each unary value by its phase, arbitrarily at zero. Pointwise the cost in distance is one minus the modulus of the product, at most its real loss against the target. The resulting unit product has mean real loss at most $`2(\delta+4T)\le258\delta`$. Apply (3) to obtain (4).

The gate's mean correlation with its approximant on the face is at least $`1-\lambda`$. It is at most $`1+\epsilon`$ times one minus the right hand side of (4), by summing prices. Therefore $`\epsilon+\lambda`$ is at least that right hand side. For the displayed choice of $`t`$ one has $`2(S+1)\le r\le8(S+1)`$. The resulting lower bound $`1/(2064(S+1))`$ contradicts (1).

At price exactly one and zero error the same argument with $`t`$ equal to the full degree gives the sharper $`S\ge2^t-1`$ for $`t\ge3`$. Quadratic signs can already come from reordering skew pairs. The argument makes no exclusion for that exception.

## Why the excess cannot be constant in this argument

For any $`S\ge3`$ take the sign of a point indicator on any number of bits, translating the point to zero. Choose $`S`$ independent uniform linear masks with signs $`\chi_j`$. Use the diagonal determinant giving the phase
```math
                       \exp\left(\frac{i\pi}{S}\sum_j\chi_j\right).
```
For instance each mask selects one of two conjugate diagonal entries. At zero the average is minus one. Elsewhere the average is the real number $`c_S=\cos^S(\pi/S)`$. Add the constant $`(1-c_S)/2`$ and multiply by $`2/(1+c_S)`$ to obtain the exact sign on every input. The price is at most
```math
                \frac{3-c_S}{1+c_S}=1+O(1/S).
```
One may also realize the same average by commuting diagonal phases for a fixed choice of masks in each summand. The example permits many summands. A smaller list suffices for the same order of *approximate* error by sampling, but (1) is already sharp in scale with exact output. High binary degree alone can no longer exclude even one such gate beyond this price. The example is a comparison for the reporting gate, not a sampler that crosses the signed gap.

There is still no obstruction here to arbitrary polynomial-time search and verification on the actual formula. Even this particular test source has directly readable pins and explicit counters if the construction order is given. A polynomial price with no limit on affine labels per term lies outside the estimate, as do unrestricted threshold operations.
