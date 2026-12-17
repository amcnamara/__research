# Changing the price of a miss before asking about the retained record

December 17, 2026. BIAS, family 947, r1875.

Consider every parity with a bounded correction, including on old gates and copies, on the [signed power-address law](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). For each one ask for performance **among the genuine hits on which that particular parity fails**. A test can select its parity after the exterior is known, independently of the reader's realized coins, reply and old input. Include the empty parity, which prices all hits.

There are two results.

1. At any fixed additive precision $`\varepsilon\sqrt k/m`$, a polynomial game on the signed layout suffices to price all these tests at once. Both players can use diagonal masks with bounded **total minority** in the recovered groups, symmetrized within each group. The adversary is initially allowed **arbitrary** minorities, without any fixed list of groups. Its replacement differs from merely rounding to majorities.
2. In the [private record experiment](the-information-in-a-randomized-record-of-the-measured-root.md), the price of a genuine gain over this stronger benchmark is unchanged to leading order at the disputed scale, even when the number of replies grows. Weighting can move the benchmark itself. The small signed table gives a strict example.

This tests a restricted collection of ways of pricing the addresses and a specified information interface. General root weights can have negative Fourier coefficients even on a changing sign basis. A guarantee on every genuine pair must pass the tests here. The reverse implication is absent.

## What is priced

Fix the early and late exterior $D$ in the generator at parameter one. Give a fixed proper unique old source independent uniform complements on its old clauses. Write $X$ for the resulting uniform old assignment. Use
```math
 m=2^k,\quad N=m^2,\quad \sigma=\sqrt{k/N},\quad
 d=ML,\quad 512k\le M\lt1024k,\quad L=\Theta(k),\quad
 r=2k,\quad e=(d)_r/d^r.
```
As usual $E$ means distinct full hits at the actual measured point. For a report $P$ write $`S_P`$ for its agreement sign there, zero on a miss of $E$. Use $P$ for the reporting player and $B$ for the pricing player. Both have arbitrary physical positions and a Boolean table on at most $h$ tapped positions with $h$ fixed. For any fixed exterior write
```math
 b_P=\mathbb E_X S_P,\qquad p=\Pr_X(E),\qquad
           g(P,B)=-\frac{b_P+b_{P+B}}{p+b_B}.                          \qquad (1)
```
The sum denotes XOR of both reports on the same words, using at most $`2h`$ taps. Indeed $`S_PS_B=S_{P+B}`$, and the weight is $`{\bf1}_E+S_B`$. The denominator is twice the probability of a hit where $B$ agrees on the two words. A positive score $g$ means separation probability $`(1+g)/2`$ under this conditional law. At a zero denominator drop the column, taking the whole game zero if necessary. Let $`\Gamma_h(D)`$ be the value to the maximizing reader of the finite zero-sum game (1), allowing mixtures on both sides. Mixtures use the individually normalized columns.

We use the ordinary full affine measurements, good core, order and signing fixed independently of all coefficients. Outside an event of probability $`O_h(m^{-4})`$, all addresses have the required high-label properties and nonzero endpoints, the erased table and grouping are recoverable, $`p=e+O(\sigma)`$, and every denominator in (1) is bounded below by a positive constant. The last assertion follows below. The rank and early support tests cost exponentially little in the old arity. These assertions and all comparisons here concern typical generator exteriors. In particular on such an exterior with a distinct measured point the two genuine words satisfy the promises. The averaging over old inputs is **after** taking the common exterior. Each of the old words is realized by changing only old clauses.

The [equal-gain law](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights) gives $`\Gamma_h(D)\ge a\sigma`$ on the good event with a fixed $`a\gt0`$. The empty pricing mask and the [unweighted optimum](a-polynomial-choice-at-the-best-fresh-address-score.md) give a matching order upper bound.

## Preserving products

Write $`K(A)`$ for the pure parity score averaged over uniform measured points with the low labels and initial latent vector replaced by fresh uniforms given each high list. Here $A$ can be any parity of the upper triangle, including the diagonal. Every pure parity has such a representation since common terms cancel. Put $`I(A)`$ for its expectation also over an independent high list. Let $`P_0`$ denote the pure part of a physical report $P$. Simultaneously outside the stated exceptional set,
```math
 \begin{aligned}
 b_{P_0}&=K(P_0)+O(k^2m^{-13}),\\[0pt]
 |K(A)-I(A)|&\le C\sigma,\qquad I(A)\ge-O(m^{-8}),\\[0pt]
 |b_P-b_{P_0}|&\le(C_h/k)(|b_{P_0}|+\sigma).
 \end{aligned}                                                        \qquad (2)
```
Use the [uniform array and minority estimates](a-polynomial-choice-at-the-best-fresh-address-score.md#the-array-reduction), the [small central recurrence base](choosing-how-much-of-the-retained-bin-to-report.md#a-partial-input-bound) and the [relative estimate at the same report](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines). In the last step, for each possible support reserve a chain per bit and condition on its at most $`2h`$ early readings. The old aggregate map still has full rank modulo those readings, simultaneously by conditioning on the other chains and taking a union. Hence the actual common-input average uses the same conditional fresh law. Apply (2) also to $`P+B`$ with its whole joint table. There is no conditioning separately on two different early assignments.

For a trial value $`0\le t\le C\sigma`$, write
```math
         H_t(P,B)=b_P+b_{P+B}+t(p+b_B).
```
The reader wants a nonpositive average against every $B$. A lower bound for the average of this expression against every $P$ works for the pricing side. Replacing both actions by their pure parts at these **linear inequalities** costs $`O_h(\sigma/k)`$ slack at the threshold. In detail, let $H$ be the pure average for any mixture of pairs. The sum of the averaged absolute means entering its first two terms is at most $`H+O_h(\sigma)`$ by their uniform lower bounds. By (2) the correction costs at most $`(C_h/k)(H+C'_h\sigma)`$ in either direction. Thus if $H$ is at most a prescribed small slack so is the corrected average up to the indicated error, and the lower direction follows by the positive coefficient of $H$ in the lower estimate. The denominator term costs at most $`O_h(t/k)`$. A price mixture used for the linear inequalities can be converted to the probability mixture of normalized columns by multiplying by their denominators and normalizing, and conversely. The lower bound on denominators converts slack to score error. This use of signed means avoids bounding a nonnegative term of order one by an absolute error of order $`1/k`$ when the target is exponentially smaller.

Now replace pure means by $K$. Suppose **one player already uses a diagonal mask** $A$. Let $P$ be the other player's arbitrary pure parity, with sign $f$ on the upper triangle of $`vv^\top`$. For toggle $`\Delta`$, Walsh orthogonality over the initial vector gives
```math
     \mathbb E_v f(v)f(v+\Delta)=\sum_j\widehat f(j)^2(-1)^{j\cdot\Delta}.
```
Modulating by the diagonal sign of $A$ translates the frequencies by $A$. Therefore the same distribution of $j$ preserves both $`K(P)`$ and $`K(P+A)`$, against **every** diagonal $A$. A diagonal reader strategy valid against all diagonal prices is valid against all pure prices. A diagonal pricing strategy valid against all diagonal reports is valid against all pure reports. These two statements suffice for the value by minimax. Replacing two quadratic masks independently by their separate spectra would fail. Two identical quadratics $`v_1v_2`$ at toggle $`(1,0)`$ have individual sign means zero but product one.

Finally $K$ is invariant under a common permutation of sites within each group. Average each diagonal player's strategy over these permutations separately. The group count profiles suffice for the resulting matrix. Only pure and independently averaged diagonal strategies have been used in this symmetry step.

## Which reporting masks matter?

For a diagonal set $A$, let $`W(A)`$ be the sum over groups of the smaller fraction of positions with either sign. A bar on a product of independent actions means uniform averaging within each group. We use the following decay, simultaneously for all profiles, where $`c,C\gt0`$ are fixed:
```math
             |K(A)-I(A)|\le C\sigma\exp(-cW(A))+o(\sigma).             \qquad (3)
```
This follows from the [exponential saving on the minority bins](a-polynomial-choice-at-the-best-fresh-address-score.md#only-a-bounded-total-minority-can-optimize). We give another derivation that will also handle the rounded profiles below. For one group with $j$ visits write
```math
      F_j(a)=\binom L j^{-1}
                 \sum_i(-1)^i\binom a i\binom{L-a}{j-i}
```
for its conditional sign at a count $a$ of negatives, with the whole term zero when the visits cannot be distinct. At a root the low mean is the probability of distinctness given all group counts times the product of the corresponding factors. At a singleton we have $`|F_1(a)|=1-2\min(a,L-a)/L`$.

Any bounded function of the high list dominated by this product on just the singletons has second norm $`O(\exp(-c_0W))`$. Indeed take independent Poisson counts of mean $`r/M`$ and retain only the half of the groups carrying at least half of $W$. Each contributes a square factor at most $`1-c_1 w`$ in expectation at minority fraction $w$, because the singleton probability is bounded below. Conditioning on the total count $r$ costs at most a constant by comparing the maximum atom of the other half's total to the central atom of the whole total. For $`j\le W\lt j+1`$ the number of profiles is at most $`\exp(C k\log(j+2))`$ by counting at most $`(j+1)L`$ minority units. At even order $`\Theta(k)`$ within the guaranteed independence, the norm of the centered average on the $N$ roots is bounded by
```math
               C(\sigma\exp(-c_0 j)+k/N)
```
by bounded Bernstein moments as in the [retained-bin calculation](what-one-reply-can-use-from-the-old-measurements.md#mean-square-over-bins). Multiply by $`C'(j+2)^{C''}`$ at Markov and sum the failure probabilities. This gives (3) with room for any fixed inverse polynomial failure. The same proof permits an additional profile of any fixed bounded minority.

For any price profile $B$, regardless of its minority sum, a uniform placement within groups gives
```math
 \begin{aligned}
 \mathbb E W(A+B)&\ge W(A)-2\sqrt{M W(A)/L},\\[0pt]
 \mathrm{Var}\, W(A+B)&\le4W(A)/L.                                   \qquad (4)
 \end{aligned}
```
For one group with minority fractions $`x,y`$, orient each mask separately so that the majority is positive. The mismatch fraction has mean $`x+y-2xy\in[x,1/2]`$ and variance at most $`4x/L`$ by the hypergeometric intersection. Passing to the smaller fraction is one-Lipschitz, so decreases the bound on its mean by at most the standard deviation and does not increase the variance. Sum over independent groups. See [minority, absolute and deviation](../lean/FractionalGroupChanges.lean).

Since $`M/L=O(1)`$, (4) implies that for sufficiently large $`W(A)`$, $`W(A+B)\ge W(A)/4`$ except with probability $`O(1/(L W(A)))`$. This holds jointly in the estimate with (3), which is uniform over every placement. Thus if $`W(A)`$ exceeds a sufficiently large fixed constant $w$, both $`K(A)`$ and the averaged $`K(A+B)`$ are bounded below by $`-ae\sigma/16`$ for all profiles, using the approximate positivity of $I$. This observation extends the [bounded-price-minority comparison](pricing-a-corrected-cut-while-keeping-specified-signs.md#why-only-a-bounded-total-minority-is-needed) in the symmetric game. In particular such a reader profile cannot be a best reply to any price mixture. One can remove all these rows, since the calibrated law does better against every price. The price strategy still uses arbitrary profiles.

## Which pricing masks matter?

For every fixed $`\eta\gt0`$ we now remove all prices with $`W(B)\gt w'`$, for a sufficiently large **constant** $`w'=w'(w,\eta)`$. There is a potential obstruction. Even with enormous minority sum, a shift nearly aligned with a good report may have a positive independent mean much larger than $`\sigma`$. Discarding this contribution via a centered estimate would change the decision. We charge it to a random whole-group mask.

At count $`b_i`$ in group $i$, independently give the whole group negative sign with probability $`b_i/L`$. Write $Y$ for this rounded price. Its distribution is independent of the reader. For each fixed $`W(A)\le w`$, including the empty mask, we claim
```math
      \mathbb E K(A+B)
          \le \mathbb E K(A+Y)
             + O_w(1/k)\,\mathbb E I(A+Y)_+ + \eta\sigma .             \qquad (5)
```
The expectations use within-group random placement as appropriate, and the positive part applies to the ideal signed mean.

First, the centered differences of **both** averages in (5) from their independent expectations are at most $`\eta\sigma/3`$. For $B$ this follows from $`W(A+B)\ge W(B)-W(A)`$ and (3). For $Y$, conditional on the high counts and averaged over the rounding, the low mean has factors
```math
            F_{j_i}(a_i)\,(1-2b_i/L)^{j_i\bmod 2}
```
times the probability of distinctness. Here $`a_i`$ is the count for $A$. This has the **same singleton bound from the original price** $B$. The simultaneous proof of (3) with the extra bounded profile applies. This explains why it matters to average over the rounding before taking absolute errors.

### The independent mean

For a distance $s$ between $A$ and the shifted profile write
```math
 f(s)=\binom d r^{-1}\sum_i(-1)^i\binom s i\binom{d-s}{r-i}.
```
The independent signed mean for their XOR is $`e f(s)`$. Extend $f$ by linear interpolation. Let $Z$ be the number of negatives in $`A+B`$ after random placement, and $`Z'`$ the corresponding number for $`A+Y`$. Their means coincide, say at $u$. Orienting $A$ to the minority in each group for computing fluctuations gives
```math
       |Z-u|\le 2wL,\qquad \mathrm{Var}\,Z\le 4wL,
```
by the same intersection bound. We do not bound the spread of $`Z'`$.

Writing $`f_{d-2,r-2}`$ for the same normalized moment with the two indicated parameters, conditioning on inclusion of two particular positions gives
```math
             f(s+2)-2f(s+1)+f(s)
                =\frac{4r(r-1)}{d(d-1)}f_{d-2,r-2}(s).              \qquad (6)
```
The relevant order remains even. Its negative part is $`O(m^{-8})`$ by the [central estimate](choosing-how-much-of-the-retained-bin-to-report.md#a-partial-input-bound). Hence $`\mathbb E f(Z')\ge f(u)-O(d^2 m^{-8})`$, by adding a quadratic on integer points to make the interpolant convex.

For $`|s-u|\le 2wL+4`$ the absolute second difference in (6) is at most
```math
                  C_w k^{-2}\big(f(u)_+ +m^{-8}\big).                 \qquad (7)
```
Here are details to handle the larger displacement than a fixed visible set. If $`|1-2u/d|\le1/128`$, all relevant imbalances are below $`1/64`$ eventually. The normalized Krawtchouk recurrence, with order at most $`2k`$, has first coefficient in absolute value below $`1/48`$ and second coefficient $`O(1/k)`$. Induction with base $`1/32`$ gives the required small bound. Otherwise orient so the imbalances are positive and at least $`1/256`$. For imbalance $b$ the successive moment ratios are between $`b(1-C j/d)`$ and $b$ at order $j$, by the [adjacent-ratio estimate](charging-a-correction-against-the-same-printed-parity.md#comparing-the-ideal-contributions). The same inequalities use $`d-2`$ on the smaller population. Thus the even moments are within constant factors of the powers of their respective bases. Between the point $s$ and either integer adjacent to $u$, the bases change by $`O_w(1/k)`$, so the powers differ by at most a fixed factor, also accounting for the order difference two. This proves (7).

Use the slope on the interval containing $u$, with either incident slope at an integer, as linear approximation. Summing differences in slope gives a remainder at $Z$ bounded by the right side of (7) times $`C(1+(Z-u)^2)`$. The linear term cancels. By [smooth](../lean/FractionalGroupChanges.lean) and the variance bound,
```math
  \mathbb E f(Z)\le f(u)+O_w(1/k)\big(f(u)_++m^{-8}\big).
```
Combine with the lower bound on $`\mathbb E f(Z')`$ and the centered estimates to get (5). We never require the whole-group rounded price to dominate at one prescribed visit count.

## A polynomial signed game

Given $`\varepsilon\gt0`$ fixed, keep $A$ with $`W(A)\le w`$ and $B$ with $`W(B)\le w'`$, choosing $`\eta`$ small enough compared to $`\varepsilon`$. Use uniform permutations inside each group separately on both sides. These finite menus give, outside the stated exceptions,

* a value $`\widehat\Gamma(D)`$ within $`\varepsilon\sigma`$ of $`\Gamma_h(D)`$,
* a common diagonal strategy giving at least $`\widehat\Gamma(D)-\varepsilon\sigma`$ against **every** pricing column, and
* a mixture of diagonal pricing columns holding **every** report down to $`\widehat\Gamma(D)+\varepsilon\sigma`$.

Indeed in the independent-low game omitted reader rows are already controlled against the pricing mixture by (4). Against the reader strategy consider an omitted pricing profile. Test the linear inequality at the obtained value $t$, of order $`\sigma`$ by calibration and the empty column. Apply (5) to the interaction and to the denominator. The whole-group rounded price is in the retained menu, so its average linear expression is nonpositive. The averaged positive ideal terms for this rounded comparison total at most $`O(\sigma)`$, since the empirical terms differ by at most $`O(\sigma)`$ and none of the terms has negative part exceeding this order. Thus (5) costs at most $`2\eta\sigma+O_w(\sigma/k)`$. This proves the three statements by the two one-sided spectral replacements, (2) and the uniform lower bound on denominators. Permuting a fixed opponent's positions here is justified against a symmetric strategy in the independent-low game. No restriction on the ordering of the originally received print is required.

To implement this comparison use the [physical grouping and the erased projection](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). The full rank of the measured linear part makes all measured points equally likely. The key quotient has equal fibers and the table gives the actual diagonal change for each representative. Check eligibility by its weight $r$. For an eligible key with changed counts $`j_i`$, enter the products
```math
          \prod_i F_{j_i}(a_i),\qquad
          \prod_i F_{j_i}(b_i),\qquad
          \prod_i F_{j_i}(a_i)F_{j_i}(b_i)
```
in the three signed averages, and zeros otherwise. These are expectations over two **independent mask permutations on the same change**. The column denominator is common throughout a pricing orbit in the independent-low game. At actual keys take the ratio of the two symmetrized averages for the program. Individual denominators in that orbit can differ by the uniform low error. In transferring a spectral probability mixture to normalized columns one must additionally weight by each column's denominator, as in the linear comparison above. Its empirical value and all the empirical entries differ from the independent-low ones by $`O(k^2m^{-13})`$. The number of profiles at either cutoff $u$ is bounded by
```math
                2^M\binom{M+\lfloor uL\rfloor}M=m^{O_u(1)}.
```
The rational entries have polynomial bit length. Solve the ordinary row and column linear programs with these entries. For example the row program chooses nonnegative weights summing to one and maximizes a common lower bound on the column scores. Use the polynomial bit complexity of rational linear programming. Dyadic implementation of the two strategy distributions and independent uniform permutations can use total variation $`m^{-8}`$ by rounding the finite cumulative tables and the successive choices without replacement. Cap the table, program dimensions, arithmetic and random bits by the stated polynomial bounds, using the earlier recovery caps and declining fairly on malformed data, failed public checks or when a denominator falls below a fixed small constant. The running-time exponent can depend on $`\varepsilon,h`$.

This is a simultaneous comparison with the full nonnegative price game (1). The [bounded menu with specified signs](pricing-a-corrected-cut-while-keeping-specified-signs.md#why-only-a-bounded-total-minority-is-needed) allows a different extra demand on actual keys and much finer error within its price class. In the opposite direction, a failure of a small menu on arbitrary signed perturbations of root weights need not affect (1). In particular the price in (1) has a plus sign.

### What crossing this value would do

Suppose the normalized genuine score of a uniform polynomial reader on **every** promised input beats $`\mathbb E_D\widehat\Gamma(D)`$ by $`3\varepsilon\sigma`$, for each sufficiently large old source in the reduction. Interpret failures in computing the benchmark as zero. This condition still implies verified randomized polynomial search by the signed comparison.

To see the precise test, generate the exterior and also complement the old names by a fresh uniform vector **only inside the old clauses**. The old assignment is now uniform independently of the exterior, even though the reader sees these clauses. On a good draw select a pure price mask $B$ by the computed dual mixture, with its within-group permutation. The denominator $`p+b_B`$ can be evaluated directly at this mask by the table. All are above a common constant. If the original report is $P$, output each of $P$ and $`P+B`$ with probability $`c_0/(p+b_B)`$ and use uniform parity on the remaining probability. Here $`c_0\gt0`$ is small and fixed. Use fair fallback if the normalization or table fails.

In the actual mean the multiplier $`1+S_B`$ on hits is nonnegative. The genuine guarantee holds on every such old complement, and averaging the multiplier times the indicator recovers the denominator. Thus the new negative mean is at least $`c_0`$ times the guarantee up to $`O_h(m^{-4})`$. The same randomized output on the substituted address has negative mean at most
```math
                c_0\big(\mathbb E_D\widehat\Gamma(D)
                          +\varepsilon\sigma\big)+O_h(m^{-4}) .
```
In this last step the pure comparisons are independent of old readings. For any fixed actual values of the early readings the same relative error bound (2) holds at the substituted address, uniformly over the reports. Thus the computed pricing strategy works even when the original choice and those readings both depend on the old complement. It suffices to run the approximation above with smaller internal tolerances. Round sampling to error $`m^{-8}`$.

The additive mask is pure so the same reservation works. To insert a parity challenge for the original old word use the [reserved row and hidden-bit extraction](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). When using a complemented old variable, adjust the corresponding affine offsets by the known row products with the complement vector, preserving the uniform printed law. Equivalently absorb the complement into the affine challenge constant. The fresh-actual difference is inverse polynomial, including before conditioning on any promise. The original verification and isolation argument applies. This gives a sufficient test. The value itself is computable on a typical print without the genuine old index. The strategy attaining it on the common game has no guaranteed improvement on the actual root.

## The price of a retained record on this game

Give the parties exactly the [record and question interface](the-information-in-a-randomized-record-of-the-measured-root.md#experiment-and-result). Here $R$ denotes the size of the return alphabet. Retain an arbitrary private state $T$ before the late draw, at information cost at most $`\lambda\log_2(N\lambda)`$ for $`c\sigma\le\lambda\le1`$. For each exterior the price may be chosen knowing the rule, **before** its realized old input and random coins. Write
```math
 U^{\rm price}=\mathbb E_D\min_B
    \frac{-\mathbb E[S_P+S_{P+B}\mid D]}{p+b_B},
                      \qquad u_R=1-2^{1-R}.
```
In the inner expectation $P$ is the actual output, which may depend on the old input. Then
```math
         \sup U^{\rm price}=\mathbb E_D\Gamma_h(D)+u_R\lambda
                                   +o(\lambda).                     \qquad (8)
```
The supremum here allows arbitrary local work. The construction below is polynomial to any fixed additive error $`\varepsilon\sigma`$ in the baseline, with a polynomial routine obtaining the old root index. That last facility is available on the parity examples, with no general acquisition claim. A per-input genuine guarantee implies the same lower guarantee in this game, up to the exceptional probabilities.

### Upper bound

Select the exact dual price mixture from $D$ alone. Work at good exteriors only, with the normalized multiplier
```math
                 \frac{{\bf1}_E+S_B}{p+b_B}.
```
It is bounded by a fixed constant. Follow the [likelihood decomposition](the-information-in-a-randomized-record-of-the-measured-root.md#why-there-are-two-prices-in-the-proof) with a reference experiment in which the old input and the state are independent conditional on the early exterior and public coins. In particular write $w$ now for the likelihood ratio, $`D_0=N\lambda/k^a`$ with sufficiently large fixed $a$, and put
```math
 g=(w-1){\bf1}_{w>D_0},\quad
 l=w-g,\quad v(x)=\mathbb E_{0,T} g(x,T),\quad
       \delta=\mathbb E_0 g\le(1+o(1))\lambda .
```
The variables $`g,l,v`$ are determined before the late choices. Both $g$ and $l$ are nonnegative, $`v(x)\le1`$, and the uniform old mass of $l$ at each state is
$`l_T=1-\mathbb E_{0,X}g(X,T)\in[0,1]`$. The pricing rule may depend on arbitrarily many late coefficients. We bound the first part with $l$ and the part with $g$ separately.

For each of the two reports $`F=P,P+B`$ let $`B_F=b_{F_0}`$ and $`J_F=I(F_0)`$. Here $P$ depends on the state and the exterior and uses its original answer rule. Then
```math
  \left|\mathbb E_0\,\frac{l S_F-l_T B_F}{p+b_B}\right|
       \le o(\lambda)+\frac{C_h}{k}\mathbb E_0 |J_F| .                \qquad (9)
```
Indeed for the reference term use (2) since $P$ is then independent of $X$ at fixed record and exterior. For $`l-1`$ use [the acceptance calculation (5)](the-information-in-a-randomized-record-of-the-measured-root.md#the-baseline-and-small-ratios) separately for each sign through ratio four, then on the range through $`D_0`$. The same estimate works multiplied by a bounded nonnegative function of the exterior and price draw. Divide it by its cap, sample the resulting probability on the receiving side and use the chosen report on success. On failure use a uniform parity whose expected score and expected ideal signed mean are both zero, since a hit changes the diagonal. This justifies the multiplier **inside** the expectation. The price is drawn independently of the state and inputs at fixed exterior. Replacing ideal by pure fresh on the small excess costs $`O(\sigma\mathbb E_0|l-1|)=o(\lambda)`$. The absolute masses weighted by $`|J_F|`$ cost at most twice the reference value, since the selected report, price and exterior have identical marginals under both laws.

For the lower estimate on signed means, the error term of (9) is harmless even when the selected reports are very biased. We have
```math
      \mathbb E_0|J_F| \le
              \mathbb E_0(l_T B_F)+O_h(\delta+\sigma),
```
by (2) and $`\mathbb E_0(1-l_T)=\delta`$. Since $`B_F\ge-O(\sigma)`$ and the denominator is bounded above and below, the same estimate holds with a fixed multiplier on the normalized main term in (9). Thus the total negative score with weight $l$ is bounded by the dual value plus $`o(\lambda)`$. Explicitly the lower bound on the sum of normalized signed means is at least $`1-O_h(1/k)`$ times the pure normalized main sum, less $`o(\lambda)`$. Replacing the pure means there by the true means costs another term of the same relative form by (2). Given the record, exterior and reply coins, $P$ has no dependence on the independently drawn price. The exact dual inequality therefore bounds the negative of the true main sum by $`\mathbb E_D\Gamma_h(D)`$, using $`0\le l_T\le1`$. In using this last inequality we use $`\Gamma_h\ge0`$, immediate also by uniform random parity.

For the excess $g$, at fixed receiver tape and exterior list the possible reports $`P_i`$. For fixed $R$ expand the event of a hit with **all** of these reports positive. With the price included, its weighted mass is a sum, with factors $`2^{-R}`$, of terms
```math
           \mathbb E\left[
              v(X)\frac{S_F+S_{F+B}}{p+b_B}\right],
               \qquad F=\sum_{i\in J} P_i .
```
The price and all possible outputs are held independent of the actual old input while making this expansion. For fixed $R$ every union of taps here has bounded size. For **one** of these terms involving a report $F$, use the [partial input estimate (2)](choosing-how-much-of-the-retained-bin-to-report.md#a-partial-input-bound) with a single active part by an independent uniform threshold on $v$. As in (9), the multiplier can be inserted by sampling. The expectation of the signed contribution of $F$ differs from
```math
            \mathbb E\left[\bar v\, J_F/(p+b_B)\right],
                  \qquad \bar v=\mathbb E_X v(X)
```
by at most $`O_{R,h}(\sigma\sqrt\delta+\delta/k+m^{-6})=o(\lambda)`$. This uses that $`\bar v`$ is fixed before the late draw. Equivalently put the threshold into the old-side retention rule with one default outcome and a power-of-two cap of two. The same estimate holds for $`F+B`$. Every nonempty-subset contribution is thus bounded below by $`-o(\lambda)`$. For the empty subset (2) of the present note gives $`J_0+J_B=p+b_B+O_h(\sigma+1/k)`$. The corresponding term is $`\delta+o(\lambda)`$. This is also the entire weighted hit mass. Exceptional draws contribute at most their ordinary probability times a fixed constant since $`v\le1`$, and can be suppressed by the same bounded multiplier.

The all-positive part therefore has mass at least $`2^{-R}\delta-o(\lambda)`$, proving the upper bound for fixed $R$. If $R$ grows without bound, use the weighted hit mass alone. In particular the cost is charged at the original information budget even when the pricing column is selected on the very same high and low data used to form the reports.

### Attainment

Use a common strategy attaining the baseline as the default. In the unrestricted finite game an exact optimal strategy is allowed. In the polynomial approximation use the diagonal strategy above. Mix true indices of probability $`q=(1-k^{-1/2})\lambda`$ with independent decoys of probability $`s=1/k`$ as in [the index construction](the-information-in-a-randomized-record-of-the-measured-root.md#recovering-the-marginal-price-by-hiding-the-true-indices). The record uses a null mark otherwise. The same information bound holds. Ask for the first separating alternative among $`\min(R,k)-1`$ independent uniform group masks at the indicated root, and take the default on failure or null.

Conditional on a correct index the alternate succeeds with probability $`u_{\min(R,k)}`$ on every hit, prior to any weighting, since every group change is nonzero. The default is sampled independently. For a decoy, conditional on being selected for a different root an alternate has fair sign on the genuine root by distinct nonzero group changes. On the same root it is negative. These conclusions hold for **each fixed pair**, also when a price depends on its old readings. Thus the decoy part has nonnegative guaranteed normalized gain. On the default part the average guarantee is $`\Gamma_h(D)`$ or its stated approximation. Since $`\mathbb E_D\Gamma_h(D)=O(\sigma)`$, the default loss caused by decoys is $`O(\sigma/k)`$. This proves (8). The construction does not choose its strategy after learning the price.

## A strict difference on the short signed table

On [the signed replay](../experiments/changing_the_price_of_a_failure_before_choosing_the_signed_answer.py) at `7cb051277`, all 32 old variants use genuine changes on the 1,236,892 names and 5,118,749 clauses. The scoring logic uses the recovered physical table and verifies the old answer using the signed parity clauses. The eight recovered group patterns in that order are

```math
            240,\ 156,\ 149,\ 184,\ 165,\ 141,\ 71,\ 198 .
```

Every trial has distinct hits. For the **diagonal** game the only nonzero binary relation among the patterns has support $`\{1,3,4,6,7\}`$, indexing from zero. Thus at least one of these five roots must be missed. Conversely there is a mask missing only each specified member. The masks in the same order are $`135,185,219,128,130`$. The best common unweighted score is $`3/4`$. In (1) the five indicated pricing columns are the five separate roots. Mixing them uniformly gives the upper bound $`3/5`$, and mixing the same rows on the other side gives the lower bound $`3/5`$. All 256 diagonal actions were checked in each direction.

For this fixed test precommit to indices one and three. From the old clauses and the three canonical readings, keep zero at index three, one at index one, and a private fair bit otherwise. Use this bit to return the mask missing only index one when zero and the mask missing only index three when one. This separates every real pair, with exactly $`1/4`$ bit of information between the old word and the record. It uses the particular recovered order of the test.

This information is necessary here with one answer bit for perfect diagonal performance. Condition on public coins and receiver tapes with zero error, and use data processing from the record to the answer. Each of the two answer masks fails at some designated member of the five. The two selected failures must be distinct. Conditional on either of those roots, a different one of the two answers is forced. If their marginal answer probabilities are $`p,1-p`$, the conditional divergences on these roots alone contribute at least
```math
              \big(-\log_2 p-\log_2(1-p)\big)/8\ge1/4.
```
This lower bound permits arbitrary private randomization at both stages.

The replay verifies 2,048 interactions of a fixed quadratic and **one diagonal side** using fresh uniform initial bits. For the change 149 the two equal quadratic factors give product one despite both having mean zero. Under this independent-low comparison the simultaneous game value is still $`3/5`$ by the two one-sided arguments. On the original short table with the initial bits **as printed**, the [three-site array parity](a-polynomial-choice-at-the-best-fresh-address-score.md#finite-distinction) separates every genuine pair with no record. Thus no nontrivial lower price applies to unrestricted parities on that small print.

The other check uses the group factors and all counts through size 24. It verifies 105,616 products and the overlap variance. The first implementation kept impossible overlaps of probability zero and attempted to evaluate them at a negative population size. The signed replay indexes exactly the feasible overlaps. At 23 negatives of 24 for each mask and every site visited, the signed loss from whole-group rounding can be two. Estimate (5) uses the distribution of the lists and does not make a pointwise claim. Reproduce with

```sh
python3.13 -B experiments/changing_the_price_of_a_failure_before_choosing_the_signed_answer.py
```

The [five finite and scalar checks](../lean/FractionalGroupChanges.lean) passed on a clean archive using Lean 4.19 at trust zero with standard axioms. The uniform estimates, minimax arguments and transfer are mathematical working results. Neither side establishes the requisite strict gain on unrestricted genuine inputs or a class conclusion.
