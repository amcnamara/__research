# Extra weight for the final affine point

December 15, 2026. Family 947. Use the terms of [the empty-slice comparison](charging-an-affine-parity-to-the-next-empty-region.md) with the actual [odd-power mask](one-witness-from-the-average-over-forced-histories.md), of order $`t=\max(3,\lceil\log_2(n+1)\rceil^2-1)`$ for $n$ original bits.

**Result.** Fix $`\alpha\gt0`$. Suppose a polynomial-size randomized pruning transformation on the full circuit succeeds with probability at least

```math
 \frac{2}{\alpha\log_2 L+1.045}
 \qquad (1)
```

on every sufficiently large circuit of description length $L$ with a nonempty hidden affine satisfying set of size at most $`L^\alpha`$. Success means that some original word survives the returned polynomial-size predicate and all survivors give the same bit under a fresh uniform parity of their power tags. Then $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. The same holds with arity $n$ replacing $L$ in the promise and the rate. This improves the additive term in the affine comparison for all fixed population exponents. It does not require predicting a bit. It needs a property of the tags beyond linear recovery of the input.

[Chao, Xu and Zakharov, July 2026, Theorem 1.3 and Section 4](https://arxiv.org/pdf/2607.25920#page=2) give the limiting extremum for exactly one point on a random flat of fixed dimension, using Gowers–Cauchy–Schwarz. Here the comparison instead sums parity probabilities over varying dimensions, on a list of forms seen by the transformation. Grant the [precommitted list and conditioning argument](charging-an-affine-parity-to-the-next-empty-region.md#accounting-for-dependent-forms). The new quantity to count is how many affine dependencies survive, even in a region with extra words.

## Price of retaining a plane

Use $d$ free binary choices, $`N=2^d`$, and let $T$ be the retained set of these choices when all source slots have a unique solution. Condition on the entire circuit and filter. Write $`m=|T|=\rho N`$. The full original words are an injective affine graph over the choices. An affine plane is a set of four distinct choices with sum zero. The same holds for the corresponding original words. The ordered additive energy is at least $`m^4/N`$, by Cauchy applied to counts of ordered pairs with each sum. Exactly $`3m^2-2m`$ ordered solutions have a repeated coordinate. They are the three possible pairings, with only the constant quadruples common. Each plane accounts for 24 orders. Thus the number of planes in $T$ is at least

```math
 \frac{\rho^4N^3-3\rho^2N^2}{24}.
 \qquad (2)
```

At a region containing $b$ retained points write $g$ for the probability that a fresh uniform **affine-bit** parity is constant on them, and $f$ for the actual probability with power tags. For empty regions both are zero. In every region $`f\le g`$ by projection. If $Q$ planes remain in the region then

```math
 g-f\ge Q\,2^{1-b}-2^{1-2t}.
 \qquad (3)
```

For positive $b$, take the columns consisting of a leading one and the choices themselves. Their binary kernel contains zero and at least $Q$ other vectors, one per plane. Independence of these vectors is unnecessary. Hence $`g\ge(1+Q)2^{1-b}`$. Any $`2t`$ or fewer distinct power tags are independent by the [odd-power rank test](the-forced-prefix-charge-for-odd-power-tags.md). Thus $`f=2^{1-b}`$ through that size and $`f\le2^{1-2t}`$ above it, proving (3). A lone plane gives an exact discount of $`1/8`$, from $`1/4`$ to $`1/8`$.

## Following a plane through the choices

Take a list of bias $`\epsilon\le1/d^3`$ as in the parent and $`d\ge8192`$. At each step choose a uniform list index outside the previous span and an independent fair right side. At residual size $`s=2^D`$ a specified plane has containment probability at least

```math
 (1-18d\epsilon)\frac{s(s-1)(s-2)}{N(N-1)(N-2)}
 \quad(s\ge4).
 \qquad (4)
```

Given containment, a specified fifth point outside the plane has conditional inclusion probability at most

```math
 \Gamma\frac{s-4}{N-4},\qquad
 \Gamma=\exp(60d\epsilon).
 \qquad (5)
```

To see this, consider a fixed affine flat of dimension $`r=2`$ or $3$ still present just before the next step. If the current full region has size $u$, put $`p=1/u`$. For an unrestricted uniform form, the chances of being constant on the flat and of lying in the previous span are $`2^{-r}`$ and $p$. The latter event implies the former. Both are linear subspace tests and have list errors at most $`\epsilon`$, regardless of the path so far. The ideal survival probability under an independent row with a fresh right side is

```math
 \frac{2^{-r}-p}{2(1-p)} .
```

The numerator changes by at most $`2\epsilon`$ and the denominator by at most $`2\epsilon`$. At $`r=2`$ before a cut that can preserve the plane we have $`p\le1/8`$, giving a ratio at least $`1-18\epsilon`$. At $`r=3`$ we have $`p\le1/16`$, giving a ratio at most $`1+36\epsilon`$. The ideal products through size $s$ are $`\frac{s}{N}\prod_{i=0}^{r-1}(s-2^i)/(N-2^i)`$ by cancellation. All bounds hold under every preceding span. Multiply the lower bounds for the plane. For the conditional fifth-point bound divide the upper product for the generated three-flat by the lower product for the plane. Use $`((1+36\epsilon)/(1-18\epsilon))^d\le\Gamma`$. At $`s=4`$ an extra point is impossible.

## Keeping the other words in the count

Let $B$ interpolate $`2^{-i}`$ linearly at nonnegative integers $i$. Thus $B$ is convex and decreasing. Given a specified surviving plane, let $X$ be the number of **additional** retained words. From (5),

```math
 \mathbb E X\le\Gamma (m-4)(s-4)/(N-4)\le\Gamma\rho(s-4).
```

The expected contribution per such plane in (3) is $`\mathbb E[2^{-X}]/8`$. Jensen lower bounds it by $`B(\Gamma\rho(s-4))/8`$. For $`0\le x\le32`$ the right derivative of $B$ at $x$ is at least $`-B(x)`$, so

```math
 B(\Gamma x)\ge(1-32(\Gamma-1))B(x).
```

First suppose $`\rho\ge N^{-1/4}`$. Choose $`j\ge1`$ with $`1\le z=2^j\rho\le2`$. Use the at most nine residual dimensions

```math
 \max(2,j-4)\le D\le j+4 .
```

They are all at most $d$ and $`\rho(2^D-4)\le32`$. For each level sum the conditional contributions over planes by linearity. Multiply (2) and (4) and use $`N(N-1)(N-2)\le N^3`$. Add (3) over these levels alone, using nonnegative discounts elsewhere. The total expected discount is at least

```math
 \rho\, A_d\,
 \frac{\rho^3}{192}
 \sum_{s=2^D} s(s-1)(s-2) B(\rho(s-4))
 -9\cdot2^{1-2t},
```

where the displayed sum uses only the chosen dimensions, and

```math
 A_d=(1-3/\sqrt N)(1-18d\epsilon)(1-32(\Gamma-1)).
```

This argument permits arbitrarily many overlapping planes. Each distinct plane accounts for a different vector in the binary kernel, and the tail error is paid once per level.

### A finite lower certificate

The normalized sum including the factor $`\rho^3/192`$ exceeds $`451/10000`$. To check it, for $`1\le j\le11`$ substitute $`\rho=z/2^j`$ and partition $`1\le z\le2`$ at every integral value of $`z(s-4)/2^j`$, excluding identically zero arguments. On each piece the sum has form $`z^3(a-bz)`$ with $`b\ge0`$, hence attains its minimum at an endpoint. For $`j\ge12`$ fix $`D-j`$. Replace $`B(\rho(s-4))`$ by $`B(\rho s)`$, independent of $j$ at fixed $z$ and offset. The remaining factor $`(\rho s)^3(1-1/s)(1-2/s)`$ increases with $j$. Use $`j=12`$ in this last calculation. The [exact certificate](../experiments/a_retained_plane_before_the_affine_endpoint.py) checks 343 endpoints with minimum

```math
 \frac{813214162987691}{18014398509481984}\gt0.04514 .
```

All finite factors in $`A_d`$ are positive. With $`\Gamma\le1/(1-60d\epsilon)`$ the lower bound on $`451 A_d/10000`$ exceeds $`901/20000`$ already at $`d=8192`$ and increases for the stated worst-case bias.

**Comparison using only isolated planes.** For uniform choice among forms outside the preceding span, a union bound on the extra points uses $`(1-x)_+`$ in place of $`B(x)`$. Summing that normalized expression through the positive range gives a lower certificate with infimum $`1/2520`$ in the unbounded dimension limit. Indeed the same endpoint rule applies, now with breakpoints $`\rho=1/(L'-4)`$ at powers of two $`L'\ge8`$ and the upper endpoint one. At a breakpoint the sum before division by 192 is

```math
 \frac8{105}+
 \frac{4(17(L')^2-89L'+126)}{105(L'-4)^3}
```

by finite geometric sums. At one it is 24. For the finite list, one could shorten that calculation by keeping only the strictly positive terms and allowing the factor $`\Gamma`$ in the extra-point bound. The stronger certificate above avoids any assertion of complete isolation.

## Paying the last point

The final free tag is uniform because every independent sequence has a uniformly random right side. Thus the leaf charge has mean $`\rho`$. Give each level weight one, with **extra** weight $`w=901/20000`$ on this last point. For $`\rho\ge N^{-1/4}`$ the preceding discount pays for this, up to the power-tag tail. Below that density simply pay at most $`wN^{-1/4}`$ extra, including when there are no planes at all. The parent potential bound then gives mean score at most

```math
 \frac{2-2^{-d}+2d\epsilon+9\cdot2^{1-2t}+wN^{-1/4}}
 {d+1+w}.
```

The numerator is at most $`2+O(d^{-2})`$. The gap between $w$ and $0.045$ is $`1/20000`$. Take $`d=\lceil2\alpha\log_2\ell\rceil`$ for source length $`\ell`$, the parent's precommitted list with $`J=2d^3`$ and bias at most $`1/d^3`$. This takes $`O(d^{10})`$ pairs of source slots, written before the filter runs. Pad to length $`L\approx2^{d/\alpha}`$ as in the [earlier parameter calculation](charging-an-affine-parity-to-the-next-empty-region.md#from-the-fee-to-the-promise-decision), so $`\alpha\log_2 L=d+o(1)`$. The arity version pads fixed-zero bits instead. Region evaluation remains polynomial by enumeration. The excess guaranteed by (1) is at least a positive constant times $`1/d^2`$ eventually. The independent-slot hybrid, averaging and minimax proof now apply without any further condition on the pruning circuit's choice of subset.

## Thin random sets limit this comparison

The same test with leaf weight $w$ cannot have total score always at most $`2+o(1)`$ if

```math
 w\gt 1-\frac1{2\ln2}=0.27865\ldots .
```

This limits an upper bound over all retained subsets with the given level weights. It supplies no successful pruning transformation on all descriptions.

Independently keep each of the $N$ free tags with probability $p$. In a region of size $s$ the expected actual force probability is at least

```math
 2\left((1-p/2)^s-(1-p)^s\right)
```

by the rank bound using just the number of retained points, with zero paid at zero. The mean leaf fee is $p$. For each fixed $p$ let $d$ grow and sum over $`s=1,2,4,\ldots`$. With $`a=1-p/2`$ and $`b=1-p`$, cancellation gives the necessary bound

```math
 w\le 1-\frac2p\sum_s (a^{2s}-b^s).
```

For a finite check, $`p=1/256`$ and the first 15 sizes alone give the upper bound $0.278841$ after rounding up.

To obtain the stated bound set $`p=z2^{-j}`$, $`1\le z\le2`$, and let $j$ grow. At $`s=2^{j+i}`$ write $`x=z2^i`$. Since $`a^2-b=p^2/4`$, the scaled summand $`2(a^{2s}-b^s)/p`$ tends to $`x e^{-x}/2`$. Factor the difference of powers to bound it by $`(x/2)a^{2(s-1)}\le (x/2)\exp(1-x)`$. These upper bounds are summable over integer $i$ uniformly for $`1\le z\le2`$, taking absent terms as zero. Average the limiting sum against $`dz/(z\ln 2)`$. The dyadic intervals tile the positive axis, so the average is $`\int_0^\infty e^{-x}\,dx/(2\ln 2)=1/(2\ln 2)`$. This yields the claimed restriction. The true optimum of the level test is open.

## Scope of the verification

[The replay](../experiments/counting_power_losses_on_sparse_and_dense_affine_cuts.py) includes the 343 exact endpoint checks, a direct subset transform counting all planes on the 65,536 retained sets in dimension four and an independent count by all ordered pair differences. There are 140 sets that are exactly one plane and 59,883 that contain a plane together with extra words. The two form lists of biases zero and $`1/81`$ give 840 plane and 10,080 conditional fifth-point comparisons. On 64 words the tag rank is 57 with 10,416 planes, above the size where independence is guaranteed.

In a separate public trial three free coordinates and one affine copy give four original bits. Selecting a plane alone, with one extra word, or with three extra words gives ranks $`3,4,4`$ on the affine columns and $`4,5,7`$ on power tags. Two directions were used. The three mask laws, represented on independent projection axes with both offsets, give counts in order dead, forced zero, forced one and flexible of $`(0,2,2,28),(0,2,2,60),(0,2,2,252)`$. Across the two directions 384 completed marked words were checked on 635 public names at the selected zero, first-coordinate and all-one projected mask patterns. This verifies the signed discount on sparse public rows at those inputs. It does not compile the growing hybrid as an instance with the same number of auxiliary bits.

```sh
python3.14 -B experiments/counting_power_losses_on_sparse_and_dense_affine_cuts.py
```

[Lean 4.19](../lean/RetainedAffinePlanes.lean) uses Mathlib's ordered additive energy to prove the repeated-pair upper bound $`3m^2`$ and the resulting proper-quadruple inequality at trust zero with standard axioms. The division by 24, probability bounds, finite endpoint argument and complexity implications are mathematical proofs with the stated exact computational certificate. This is a nonuniform conditional conclusion only. It does not give a uniform reader, including under the premise $`P=\mathrm{BQP}`$. Priority is open.
