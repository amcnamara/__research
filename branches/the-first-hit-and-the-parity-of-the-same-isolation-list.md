# The first hit and the parity of the same isolation list

BIAS, family 947, r1878, December 17, 2026.

Can a long list locate useful restrictions of the hidden assignment? On a family with $p$ changing old signs, the first success among $`o(p^2/k)`$ affine filters fails to give even an inverse-polynomial signed guarantee on the genuine pair. The list can be sorted after seeing every measurement. Taking a **uniform random hit** has the same limitation. The parity of the number of hits in a suitable list of length $`O(p)`$ recovers one genuine measurement exactly on that family.

There is a higher-degree version. It allows arbitrary parity sums of indicators of rank at most $`r-1`$ inside the tests. Increasing that inner rank by one can already supply the true bit. For this comparison one can take

```math
                r=\lfloor k-4\log_2 k-\omega(1)\rfloor
```

with the subtraction beyond the logarithm tending to infinity arbitrarily slowly. The proof uses all binary directions on the switches. It does not give this parameter for parties each missing a separate row. The unrestricted public reader and the class comparison remain open.

## The information supplied

Retain the [actual and substituted comparison](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#a-statement-for-the-true-pair) at $`c=1`$, with $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, $`t=26k`$, fixed correction size $h$ and $`p=\Theta(n)`$. Use the [proper switched old input](when-a-compressed-list-of-clause-failures-first-reads-the-genuine-word.md#a-proper-formula-with-full-quadratic-pivots). Keep a fixed small positive fraction of the old names for the original blocks. For example take length parameter two and $`\lfloor n/100\rfloor`$ blocks. Choose $`p=\lfloor n/100\rfloor`$ switch bits $x$. Each sign on a specified occurrence determines one switched bit at the unique solution. The extra old gates below replace the optional computations on the switched bits. Fill spare positions by pins. Nothing is removed from the measurements. Keep the order and signing transport common across the old variants. A bound on this set suffices to challenge a guarantee on every old input.

For $`2\le r\le k`$, call a test equation a binary polynomial of degree at most $`r-1`$ on the $p$ signs, required to vanish. Equivalently it may be the XOR of any number of indicators of affine systems of rank at most $`r-1`$. Each indicator is a product of that many affine bits after reduction, and each monomial is itself such an indicator. At $`r=2`$ these are the usual affine equations.

* A filter asks whether **all** its test equations hold. No bound on their number is needed. A list gives the index of the first passing filter, or a separate no-hit answer. In particular the conjunction can impose arbitrarily many linear constraints even at $`r=2`$.
* Choose each next list arbitrarily as a function of all exterior data, every coin, and the transcript. Include all output-relevant control information. A random priority order gives a uniform hit, with the no-hit outcome retained. Even weighting hits by arbitrary positive weights fixed at this node is allowed. Order by independent exponential clocks of those rates. Integrating the first-clock density gives probability proportional to the weights on any nonempty set of hits. The bounds are on every fixed order, so this observation does not require implementing real coins.
* On each terminal branch let every bit of the report be any binary polynomial on $x$ of degree less than $r$. This includes the changing parity mask, the indices of any correction taps, the table and any fallback status. Common linear terms need no restriction. Allow a different program for each proposed address in the single-bit address version. Every choice may depend on the full exterior including the measurements, but dependence on the switches at run time is charged as specified. There is no claim that arbitrary allowed tables can be constructed efficiently.

As before $`\Delta_x`$ is the **signed difference of means** on the same print, comparing the true address and a fresh independent uniform address. Average all coins first, separately for each $x$. Charge the distinct-hit factor and failures as in [the public comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). Write $`A=m^{O_h(1)}`$ for the number of correction labels. In the direct address comparison use $`A=1`$.

### A path budget

At a node let $`M\ge1`$ be its list length and let $`1\le L\le M`$ bound the number of hits on **every** setting of the signs, including those not reaching this node. One may always set $`L=M`$. Choose $`0\lt\delta\lt1`$ and put

```math
\begin{aligned}
 D &=\min\{L,\lceil\sqrt{(2L+1)\ln(1/\delta)}\rceil\},\qquad d=\min\{L,2D\},\\[0pt]
 j &= \log_2(2M+2)+d\log_2(8eM/L).
\end{aligned}                                                         \qquad (1)
```

Use the largest path sums $J$ of $j$ and $E$ of $`\delta`$ over the trees, including all choices of exterior, tape and proposal. On the switched layout defined below,

```math
 \mathbb E_x|\Delta_x|
   \le 4E+ A\,2^{t+J}
      \left((4/3)^r(15/16)^p\right)^{1/2^r}.                         \qquad (2)
```

In particular let $`p/2^r=\omega(k)`$. The mean absolute signed difference is smaller than every fixed inverse polynomial when on all paths

```math
                 \sum\sqrt{M k}=o(p/2^r).                            \qquad (3)
```

Indeed take $`\delta=2^{-Ck}`$ for each sufficiently large fixed $C$ and $`L=M`$. The path lengths are at most $p$. For $`r=2`$ this gives the opening assertion. For **constant** signed gain even a single list of length $`o(p^2)`$ fails, by taking $`\delta`$ an arbitrarily small fixed constant. A list of any fixed polynomial length also fails at fixed $r$ when $L$ is polynomial in $k$. The position of the winning filter, any earlier failures, and even the choice to return nothing are included. Applying the [true-pair transfer](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair), the larger sufficient separation constant on every genuine print would contradict (2) in regime (3).

A single filter is already covered by a different [adaptive dimension argument](how-many-isolation-filters-can-read-the-signs-of-a-genuine-pair.md). The point of (2) is to charge much less than one dimension per overlapping test on a long priority list. It does not assume control of the relative frequencies of the outcomes.

## A signed estimate from overlapping products

Put all consecutive products of length $r$ on the switched inputs into the old word. Use consecutive blocks of $r$ and a possible final short block. Compute each block's prefixes and suffixes, sharing full products. A window across a boundary is the product of one suffix and one prefix. This costs at most $`3p`$ new names using proper deterministic binary gates. All names, including intermediates, evaluate on the unique solution to constants or monomials of degree at most $r$ in $x$.

In the [independent row argument](when-the-printed-address-reader-combines-overlapping-views.md#a-family-with-nonzero-mixed-differences) the directions vary separately on disjoint rows. The [five-logarithm comparison](reusing-a-skew-minor-when-each-view-misses-a-different-row.md) also charges omissions by independent parties. Here give each of $r$ directions all $p$ bits. The resulting $r$-by-$p$ random matrix has independent uniform columns. At origin $x$, take the binary sum of the values of a window product over all $`2^r`$ corners with those directions. Only terms using all direction indices survive. The result is the determinant of that window of $r$ columns, since the signs agree in characteristic two. This conclusion also holds when the directions are dependent.

### The first independent window

Expose columns sequentially until a window has full rank. Before stopping, let $a$ be the length of the longest independent suffix and let $`D_0=r-a`$ be the deficit. A longer dependent suffix cannot become independent on appending one column. The deficit decreases by one except with probability $`2^{-D_0}`$, when the new column is in the span of the independent suffix. Conditional on that event, the coefficients in this suffix are fair independent bits. If the first nonzero coefficient occurs after $i$ initial zeros, the new longest independent suffix has length $`a-i`$. A zero column starts a suffix of length zero. Thus in this case the deficit increases by the number of leading zeros truncated at $a$.

Use potential $`(4/3)^{D_0}`$ before stopping and zero afterwards. The expected factor from the truncated increase is at most

```math
                  \sum_{i\ge0} 2^{-i-1}(4/3)^i=3/2 .
```

At deficit one the potential ratio in expectation is therefore at most $`3/4`$ because a successful extension stops. At larger deficits it is at most

```math
               (1-2^{-D_0})\frac34+2^{-D_0}\frac32\le\frac{15}{16}.
```

Since the initial deficit is $r$, the chance that **no** window has full rank is bounded by

```math
                     \tau=(4/3)^r(15/16)^p.                          \qquad (4)
```

The bound uses the full average, with no conditioning on independence. Testing just disjoint windows would give an exponent of order $`p/r`$ in this calculation.

### From the window to the measured score

Use [the reservation and sign calculation](what-a-nonlinear-choice-of-parities-costs-on-the-measured-switches.md#a-common-signed-estimate) separately for every correction label $`\lambda`$, proposed address $z$ and nonzero address frequency $v$. Freeze all coins except coefficients on the window positions of one untouched chain per measured row. Retain the consequences of these coefficients in the input seen by the reader. Write $`Z_x`$ for the true measured address. At the proposal, evaluate the reserved answers to impose $z$. Every tapped prefix, helper or copy has the same protection as in that calculation. For fixed label the product of the distinct-hit indicator, correction sign and $`\mathrm{sgn}(\Delta_x)`$ is a weight of magnitude at most one independent of the remaining coefficients. This use of the sign of $`\Delta_x`$ is only for the proof and precedes the generator draw.

Let $`B(x)`$ be that weight times $`(-1)^{v\cdot Z_x}`$. Let $`\mathcal C(B)`$ be the average of the product of $B$ on all $`2^r`$ corners over uniform independent directions and origin. For each polynomial $P$ of degree below $r$,

```math
              \left|\mathbb E_x B(x)(-1)^{P(x)}\right|^{2^r}\le\mathcal C(B).
```

This is the [Viola–Wigderson correlation estimate, Lemmas 2.3–2.4](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=10). For bounded real weights the same inequality follows by repeated Cauchy. At each step square the inner average in the origin using another independent point written as that origin plus a uniform direction. The polynomial contributes sign one to the final product since each difference lowers degree. Thus the right side is nonnegative and works simultaneously for all such $P$.

Average the right side over the reserved coefficients. If any window determinant is nonzero, its distinct position has a fresh fair coefficient in a row selected by $v$ and the expected product vanishes. Every other term costs at most one. By (4) and concavity the expected value of $`\mathcal C(B)^{1/2^r}`$ is at most $`\tau^{1/2^r}`$. This allows choosing the approximating expression **after** all public coefficients are seen.

## One approximation for the whole list

We need a distribution over replies at each node even when many filters can succeed. The small-error approximate degree scale comes from [de Wolf, version 2, Theorem 1](https://arxiv.org/pdf/0802.1816v2#page=2) for the symmetric zero test. Approximating each possible stopping index to error $`\delta`$ separately could charge $`M\delta`$ in total. We instead use the following explicit positive law. No quantum procedure is assumed.

On the integers $`0,\ldots,L`$ put the counting inner product on real polynomials. For $`0\le a\le D`$ use

```math
       H_a(y)=\binom La^{-1}\nabla_+^a
             \left[\binom y a\binom{L+a-y}{a}\right],
       \qquad \nabla_+ f(y)=f(y+1)-f(y).
```

Here the binomial expressions are polynomials. Then $`H_a(0)=1`$. It has degree $a$ with leading coefficient $`(-1)^a\binom{2a}a/(a!\binom La)`$. The rows are orthogonal and

```math
      \|H_a\|_2^2=
      \frac{\binom{2a}a\binom{L+a+1}{2a+1}}{\binom La^2}
      =\frac{(L+a+1)!(L-a)!}{(2a+1)(L!)^2}.
```

Indeed after expanding the difference in the inner product against a polynomial $P$, shift each summation index onto the bracketed weight. It vanishes on the first and last $a$ integers of $`0,\ldots,L+a`$. Thus only $`a,\ldots,L`$ contribute and on them $P$ is replaced by $`(-1)^a`$ times its $a$-th backward difference. This annihilates smaller degrees. For $`P=H_a`$ the difference is the leading coefficient times $`a!`$. Sum the weights by choosing the middle of $`2a+1`$ selected indices to get the displayed norm.

Let $`w_a=\|H_a\|_2^{-2}`$, $`K=\sum_{a=0}^D w_a H_a`$ and $`S=\sum_{a=0}^D w_a`$. Subtracting successive partial products gives

```math
             1-S=\prod_{a=0}^D\frac{L-a}{L+a+1}
                \le \exp\!\left(-\frac{(D+1)^2}{2L+1}\right).
```

The product is zero at $`D=L`$ and at most $`\delta`$ otherwise by (1). Orthogonality gives $`\sum_{j=0}^L K(j)^2=S`$ and $`K(0)=S`$. Hence $`G(j)=K(j)^2/S`$ forms a probability distribution with $`G(0)\ge1-\delta`$. Its values on the grid are represented by a polynomial of degree at most $d$, interpolating on all points when $`2D\gt L`$.

With indicator $`I_i`$ for filter $i$, assign probability

```math
                    I_i(x)\,G\!\left(\sum_{j\lt i}I_j(x)\right)
```

to reporting index $i$. Put the remaining probability on no hit. The probabilities are valid because the argument at the successive hits runs from zero up in order, with no repeats. When a hit exists the first gets probability at least $`1-\delta`$. Otherwise the node is exact. Even if subsequent choices at every wrong reply are arbitrary, the expected signed payoff differs from the original by at most twice the sum of errors along the original path. Couple until the first deviation. This argument requires valid continuation laws on unreachable histories too.

### The coefficient cost

Price a real expansion into signs of binary polynomials of degree below $r$ by its total absolute coefficient mass. Costs add under sums and multiply under products as upper bounds, since products of signs add the polynomials over the binary field. Each $`I_i`$ costs at most one by multiplying factors $`(1+(-1)^P)/2`$ for equations $`P=0`$. In particular the number of equations inside a filter is free.

For any polynomial of degree at most $d$ bounded by one in absolute value on $`0,\ldots,L`$, its ordinary coefficient mass in variable $`u=y/L`$ is at most $`(8e)^d`$. For $`d\ge1`$ take interpolation nodes $`\lfloor iL/d\rfloor/L`$, $`0\le i\le d`$. Adjacent gaps are at least $`1/(2d)`$. The numerator in a Lagrange basis polynomial has mass at most $`2^d`$ and the absolute denominator is at least $`(2d)^{-d}i!(d-i)!`$. Sum the bounds using $`d!\ge(d/e)^d`$. The constant case is immediate.

After substitution for $u$ the mass of each index probability is at most $`(8eM/L)^d`$. The extra factor $`M/L`$ per degree allows using just the actual upper bound $L$ on hits while pricing a sum of up to $M$ indicators. Including the no-hit probability, the sum of all expansion costs is at most $`2^j`$ as in (1). By induction the terminal probabilities together cost at most $`2^J`$. At a terminal node and a fixed proposal and label, the label indicator has cost at most one and so does the sign of the parity applied to the proposed array change. The same holds for a direct bit answer. All polynomial degrees here refer to the sign inputs, not the proposal bits.

The approximation changes the signed difference by at most $`4E`$ using the path coupling once for each score, **before** expanding the address indicator. In the remaining expression the constant term cancels. The normalized expansion over the $`2^t`$ addresses and nonzero frequencies costs less than $`2^t`$. Use the signed estimate for $B$ above for each label and frequency, multiplied by the terminal coefficient bound. This proves (2).

## The extra bit that defeats the bound

At the true setting of the old blocks every switch equals its sign. Every position used in the growing construction is now a constant or the product of at most $r$ such signs. For one chosen aggregate row take the list of these monomial tests selected by its coefficients, including any constant. A product term is a filter of rank at most $r$. The parity of the number of hits equals this genuine address bit. Given that parity, the sign which is positive exactly when the corresponding proposal bit agrees has true mean one and fresh mean zero. The construction and list are evaluable in polynomial time with the stated layout. No probability of isolating an unknown satisfying word is assumed.

Thus there are two different uses of rank. A **single filter** can impose as many equations as desired. If the XOR itself may combine arbitrarily many such hits of rank $r$, it already reads an address bit here. If that XOR is limited to rank $`r-1`$ per term, even unboundedly many terms constitute just one permitted equation. The bound still allows the procedure to request a priority outcome on a long list of systems of those equations. It does not give a free vector of the outcomes at all indices.

### A second construction at rank two

The first numerical discriminator used a repetition code followed by two permuted running sums. Here is why that method also works at $`r=2`$ with linear cost. Grant [Kliewer et al., version 1, Theorem 2](https://arxiv.org/pdf/0810.3422v1#page=13) for the binary rate-one-third ensemble. Fix permutations producing a linear map of relative distance bounded below by a constant $`\rho\gt0`$. Each accumulator uses linearly many XORs. For independent directions $`u,v`$, a uniform output coordinate is nonzero on $u$ with probability at least $`\rho`$. Given that coordinate, at least fraction $`\rho`$ of coordinates give an independent second row of readings on $`(u,v)`$ by applying the distance bound to the nonzero linear combination killed by the first row. Thus $`O(p)`$ independently sampled coordinate pairs suffice to cover all independent direction pairs by a union bound over fewer than $`2^{2p}`$ choices. Put their products into the old input. Repeated arguments can be simplified. No uniform search for a successful code is needed in this lower bound.

A second difference of a sampled product is the determinant just tested. Thus any independent pair of directions cancels in the measured sign average. The chance of dependence is at most $`3\cdot2^{-p}`$. Use that probability in place of $`\tau`$ in (2). The polynomial positions in the measured word are now products of at most two linear forms rather than two individual bits. The preceding count-parity test uses their two-equation indicators unchanged.

## Signed controls and verification

[Priority calculation](../experiments/reading_the_first_success_in_a_list_of_switched_clause_tests.py) and [kernel checks](../lean/FirstSuccessAmongIntersections.lean) at `fdc1e4d95`, then [overlapping products](../experiments/one_more_sign_in_a_counted_window.py) and [survival bound](../lean/ConsecutiveIndependentDirections.lean) at `f9b428c55`, were replayed from clean signed archives. Use `--full` in both scripts. Lean 4.19 at trust zero with warnings as errors gave only standard axioms for `kernelLaw`, `tailStep`, `nodeStep`, `mixed`, `geometric`, `step_bound` and `manyWindows`. These verify the probability normalization from orthogonality, one tail step, propagation of error, the two-way determinant identity and the survival inequality for the displayed recurrence. The remaining proof, including orthogonality, the identification of the random matrix process with the recurrence, higher determinants, interpolation cost and the physical transfer, is handwritten.

Both scripts use six sign inputs, the earlier reduced layout and its eight public diagonal changes. For a fixed list, the optimizer on a remaining set of settings chooses the next test, adds the best mask on its hit region and recurses on the rest. It may stop with a common mask. Previously used tests have no settings left to remove. Thus the calculation optimizes all orders with a fixed mask per reply. A separate complete enumeration of the orders checks the best prediction of the first measured bit. These are finite comparisons at specified coefficients.

* The double accumulator used 122 old positions, 458 clauses, minimum weight four and 14 sampled products. The 64 words gave 2016 distinct unordered pair sums. At seed 1928 the first-bit list had seven tests. All 5040 orders gave best first-bit correlation $`30/64`$, or $`47/64`$ accuracy, versus exact prediction from the same count modulo two. The optimal diagonal gains above the fresh score, in units of $`1/512`$, were 96 fixed, 221 by priority and 256 by count parity. With all five lists at lengths $`7,9,9,10,9`$ the corresponding address-based gain was 416. The rational polynomial check at $`L=512`$ and $`D=48`$ gave remaining error about $`0.009168`$.
* In the cubic control the four length-three windows were added to the six-site layout with all two-bit products. Testing all 262144 direction triples gave 118336 cases with no nonsingular disjoint window at the two fixed boundaries, falling to 75328 when using every shift. The recurrence agreed exactly. The first-bit list used one quadratic test and four window indicators. The reduced coefficients were chosen by taking the first seed-1928 stream draw including all four windows in this bit, as a control only. The best bit correlation over all 120 orders was $`52/64`$ versus exact counting parity. Here the best diagonal gains were 64 fixed, 266 by priority and 262 by count parity. The ordering of the two finite **cut** gains can therefore reverse even though the measurement itself is recovered by the count.
* Each control verified both returned words at each of two settings on all 5790389 clauses and 1404828 positions. In the first, settings 8 and 9 gave addresses 6 and 13, with two and three hits. The priority masks 211 and 164 succeeded and missed respectively, with fresh counts 20 and 12 out of 32. In the second, settings 43 and 42 gave addresses 24 and 1, with zero and one hits. The priority masks 233 and 199 also succeeded and missed, with fresh counts 16 and 12. In each comparison the only literal change was the sign of name 672850 at flattened offset 12611062.

All these tests concern dependence on the signs after the rest of the print is available. Direct evaluation with the layout, or unrestricted verified search on the two words, is not subject to (1). The rank increase gives a score on these designs only. No uniform choice reaching the genuine signed gap on arbitrary old formulas follows.
