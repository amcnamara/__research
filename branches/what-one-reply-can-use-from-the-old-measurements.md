# What one reply can use from the old measurements

December 17, 2026. BIAS, family 947, r1875.

In the [signed genuine and substituted experiments](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at parameter one, allow a processor to keep **any** one of $B$ values from the old input before the high and other late coefficients are drawn. It can see all the early measurements, the fixed layout, the old clauses and even the uniquely determined old word for the upper bound. The receiver sees the entire exterior and can specify **any binary question about that retained value**, after seeing the late data. It receives just one bit, then outputs a parity corrected at any fixed $h$ positions. Give both sides all the early exterior, public coins and private coins. There is no other transmission of old information, even in timing. Fix all coins for impossibility. This concerns the same [split by old clauses](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#what-is-held-back) with uniform independent complements inside the old formula, and exterior fixed independently of the old complements. The choice of what to retain may be nonuniform. The projection to the retained data is the only dependence of the binary answer on old information, even if the question contains the entire exterior. We average over inputs for the upper bound.

Let $`N=m^2=2^{2k}`$ count roots, $`\sigma=\sqrt{k/N}`$, $`e=(d)_{2k}/d^{2k}`$ be the chance of full distinctness, and use the two normalized scores from [the preceding one-bit calculation](when-choosing-the-larger-contrast-loses-on-the-real-pair.md),

```math
         U=-\mathbb E S_{\rm act}/e,\qquad
         V=\mathbb E(S_{\rm syn}-S_{\rm act})/e.
```

The actual excess over chance is $`U/2`$ on distinct trials. The remaining false promises cost $`O(m^{-4})`$. Take $`B=2^q\le N`$, $`D=N/B`$. Define $`u_i=\binom{2i}i/4^i`$.

* The maximum $U$ has order $`\sqrt{(k+B)/N}`$. In particular **to exceed every constant on the prescribed scale one needs and, with the stated old computation, suffices to have** $`q-\log_2 k\to\infty`$. With all $q$ bits sent the [earlier rate](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#giving-a-gain-only-on-the-indicated-bin) was $`\sqrt{kB/N}`$ up to saturation.
* If $`B/k\to\infty`$, the maximum genuine $U$ is $`(1+o(1))u_D`$. One answer about the **first** $q$ canonical root bits achieves this relative accuracy at **each** distinct key of a typical exterior. In this regime the same procedure has $`V=(1+o(1))u_D`$. The upper bound on $U$ permits unbalanced cells and any dependence on the early data. The lower bound uses a polynomial-size question. Neither claim requires $`D`$ bounded.
* For bounded $`B/k`$, a genuine gain of order at least chance, in the sense $`U\ge-O(\sigma)`$, implies $`|V|=O_h(\sigma)`$. We keep the qualification because two tapped positions can buy [a contrast with poor separation](one-old-reply-to-a-choice-of-affine-rows-on-the-measured-address.md#a-visible-trigger-detects-the-real-setting).

Attainment presumes that the old computation can obtain the $q$ retained readings. The full signed replay below uses a polynomial calculation on the old clauses and receives no assignment or generating labels. It is a restricted source. We do not give a general method to get the summary from arbitrary old clauses. Nor do we charge a joint reader that can revisit those clauses after seeing the late input.

## Why use a smooth decision?

For each of the $B$ equal bins, the better of two masks depends on the sign of a sum. Approximating the decision probability to ordinary halfspace accuracy can lose the entire coefficient of a single root. In particular [Diakonikolas, Gopalan, Jaiswal, Servedio and Viola, version 1, Theorem 1.2](https://arxiv.org/pdf/0902.3757v1#page=2) uses independence at order $`C\epsilon^{-2}\log^2(1/\epsilon)`$. Here the high lists have only $`\Theta(k)`$ independent evaluations, and $`D^{-1/2}`$ can be exponentially small in $k$. Instead change the decision, and pay its regret on the sum before returning to the individual coefficients. We use two facts about the same Fourier smoothing below.

Write

```math
   \psi_\lambda(x)=\frac2\pi\int_0^\lambda(1-t/\lambda)
                      \frac{\sin(tx)}{t}\,dt .
```

It is odd and increasing with derivative $`2(1-\cos(\lambda x))/(\pi\lambda x^2)`$, extended at zero. Its limits are $`\pm1`$. For instance the integral of the derivative on the positive axis is one, by integration by parts and the Dirichlet integral. The latter follows by inserting $`e^{-su}`$ in $`\int_0^\infty \sin(u)/u\,du`$, evaluating as $`\arctan(1/s)`$ by integrating the damped cosine, and using the uniform tail bound by parts. In particular

```math
             0\le |x|-x\psi_\lambda(x)\le 4/(\pi\lambda).
```

For $`\lambda=\lfloor k^{1/4}\rfloor`$, truncate sine through degree $`2j-1`$ with $`j=\lfloor k/1024\rfloor`$, getting a polynomial $P$. For a sum $X$ of independent centered bounded variables of magnitude at most four divided by the square root of their number, $`\|X\|_p\le C\sqrt p`$ by the bounded independent moment bound. Hence

```math
  |\psi_\lambda(X)-P(X)|\le
       \frac{2(\lambda|X|)^{2j+1}}{(2j+1)!},\qquad
  \|\psi_\lambda(X)-P(X)\|_2\le
       (C\lambda/\sqrt j)^{2j+1}=\exp(-\Omega(k\log k)).
```

The same bound holds under independence through $`4j+2`$. A direct Taylor expansion of a Gaussian smoothing at the growing scale would not give this estimate by the same moment argument.

## One bit for all bins

Use [the public group vectors](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible) $`J_z`$ on the $M$ recovered cells. Use the [canonical order of the root forms](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout) and partition by the first $q$ of them. This partition is fixed before the late draw. Retaining the index on the old side and computing the table of root differences on the receiver side use only these forms and the exterior, once the old side can obtain the readings.

Choose a uniform ordered pair of group masks with all four joint patterns equally frequent. Let $`A_z,B_z`$ be the two parity signs at $`J_z`$. For a bin let

```math
    Z_z=(A_z-B_z)/2,\qquad X=\frac1{\sqrt D}\sum_{z\text{ in bin}}Z_z .
```

Use the first mask on this bin with probability $`(1-\psi_\lambda(X))/2`$, the second otherwise. The receiver generates one decision bit per bin and asks which bit indexed by the retained value is required. It learns only that bit. The masks lift to full diagonal parities. A genuine distinct key sees the resulting mean of $`(A_z+B_z)/2-Z_z\psi_\lambda(X)`$. Every suffix at that root uses the same rule.

For each fixed mask pair on fresh high data through the available order $T$, all visits give two independent fair signs. For truly independent roots, exchangeability makes the expected sign at each root

```math
       -\frac{\mathbb E X\psi_\lambda(X)}{\sqrt D}
          =-u_D+O(1/(\lambda\sqrt D)).
```

Indeed $`\mathbb E |X|/\sqrt D=u_D`$ by the sum of $`2D`$ independent fair signs. To pass to a fixed printed exterior, replace the smooth decision by $P$ in the coefficient calculation. Every coefficient is now a polynomial in signs supported on at most $`2j+1`$ roots per monomial. Its second moment is bounded by a constant, by the preceding error estimate, and the paired moment uses at most $`4j+2\le T`$ roots for large $k$. Thus all the needed polynomial expectations agree with the independent-root experiment.

At two ordered mask pairs use the three nonconstant sign characters of each pair at a single root. Their cross matrix has entries $`(1-2|u+v|/M)^r`$, $`r=2k`$, where $u$ and $v$ range over the respective two masks and their sum. Its norm is at most three times the largest absolute entry, and at most one by Cauchy. Products on unequal sets of roots have zero cross expectation. On matching nonempty sets the cross matrix is the tensor power, so has norm no larger than the single-root norm. Subtracting the constant term and summing the other terms by Cauchy bounds the covariance of a polynomial coefficient at the two pairs by a constant times this norm. This is the [balanced-mask calculation](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice) with three nonconstant characters.

Average the two pairs independently. Each of the three masks on either side is marginally uniform balanced. The expected maximum is at most the sum of nine expectations, each bounded by $`(M+1)(2k/M)^k`$ by comparing with unconditioned bits and pairing indices. Thus the variance over the high draw of the mask-averaged polynomial coefficient is $`O(k m^{-8})`$. Use tolerance $`1/(k\sqrt D)`$, take a union over the $N$ roots and return to the smooth function by the squared Taylor bound and Markov. Failure is at most $`O(k^3 m^{-4})`$, in addition to the public recovery failures. The same proof allows the further union over all prefix lengths. This proves the pointwise gain, since $`u_D\ge1/(2\sqrt D)`$. It also proves the genuine average lower bound. When $B$ is small the [calibrated parity](one-public-parity-law-with-equal-gain-at-every-legal-address.md) supplies the other term and needs no answer.

For the matched score a fixed mask from the balanced pair has expected squared fresh mean $`O(1/N)`$. In fact the high sign weighted by $`p_H`$ has the tiny full-population balanced Krawtchouk mean and the roots are pairwise independent. The low sampling error costs $`o(1/N)`$ in the square by the same polynomial evaluation independence. For either choice, even depending on the real bin, the mean absolute fresh cost is bounded by the sum of both absolute means. This is $`O(1/\sqrt N)=o(u_D)`$ when $`B/k\to\infty`$.

The uniform cost can use the finite lists themselves. There are at most $`4^M`$ mask pairs and $N$ roots. Use a power-of-two tape with equal slot counts per pair and overflow of mass below $`m^{-5}`$, with fair parity on overflow. Compute the polynomial $P$ from the sine series, clip $`(1-P)/2`$ to $`[0,1]`$ and round the resulting decision probability to error below $`m^{-5}`$. The clipping error relative to the target is bounded by the same Taylor estimate in mean square. All coefficients are rational except for powers of $`\sqrt D`$ and $`\pi`$. Rational square root bisection and the arctangent series at $`1/5,1/239`$ via Machin's identity suffice. With $`O(k^3)`$ bits after the point, ordinary exact rational evaluation of the truncated series at these approximations suffices since term sizes and derivatives on the possible sums are at most $`2^{O(k^2)}`$. Check the size, recovered groups, bin counts and the earlier public caps first. Fail fairly on any violation, retaining polynomial time and random-bit bounds even on malformed inputs.

## From old summaries to disjoint bins

For the converse work before the promise checks. The measured address is uniform under the old flips except on the usual negligible rank failure. Write $`p_i(z,y)`$ for the probability of retained value $i$ conditional on the root and measured suffix, and $`p_i(z)`$ for the average over the suffix. All this is fixed before the late draw.

Use the [low estimate with an old part](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#the-weight-of-a-single-part) simultaneously at every root and on every retained value. This costs error $`\tau=k^6m^{-12}`$ per part per root, summing to at most $`B\tau=o(m^{-5})`$ on averaging over roots. In detail, for each support freeze the exposed positions as in [the protected coefficient calculation](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels), including the initial polynomials at up to $`4h`$ visible vertices. The high list remains independent of this freeze. At a given point all old evaluations use the **same** remaining late gates. Average over the old evaluations at this point with the part indicator before using interpolation. The conditional mean for a corrected parity minus the pure one still vanishes without visible changes and still sees the ordered hits only at the visible sites. All coefficients, including the weighted visible-string frequencies before the freeze, can use the same $`2k^4`$ independent low evaluations. The union over the parts costs at most another $N$.

For a pure report the resulting contribution at a root and part is $`p_i(z)F(H(z))`$, with $F$ the exact low conditional expectation including the hit indicator. It is a convex combination, independent of the root and the part, of the analogous diagonal functions by [autocorrelation](a-polynomial-choice-at-the-best-fresh-address-score.md#the-array-reduction). Here we keep the exact low functions since the desired accuracy can be exponentially small. Each diagonal function uses just the physical counts within groups. Let $`I_F=\mathbb E F(H)`$ under one fresh list. The even Krawtchouk estimate gives $`I_F\ge -m^{-5}`$ for large $k$.

For the correction difference use the [centered marked bound and ideal comparison](charging-a-correction-against-the-same-printed-parity.md#the-centered-error-pays-for-hitting-the-support) at the coefficient level, as follows.

* Before contracting the two Fourier rows in the outside variables, divide each difference coefficient at $`(z,i)`$ by $`p_i(z)`$ if positive and use zero otherwise. It is a function $G$ of the high list, which may depend separately on $z$ and $i$. Its absolute value is at most two and at most twice the sum over the marked groups of their occupancies times the number of marked vertices there divided by $L$. The marked groups are those meeting the exposed vertices. Thus $`\|G\|_4=O_h(1/k)`$. The other groups contribute their usual factors, the moments of signs without replacement; no exposure changes their counts.
* The fresh-list mean of the contracted correction difference is bounded in absolute value by $`C_h p_i(z)(|I_F|+m^{-5})/k+O_h(\tau)`$ **before division**. Indeed after a visible pattern the remaining moment is bounded relative to the corresponding full moment or by $`O_h(m^{-5})`$. Apply the half sum of squares to the two Fourier rows and sum over the visible strings with their initial frequencies. The visible-hit probability is $`O_h(1/k)`$. This is [the ideal contribution estimate](charging-a-correction-against-the-same-printed-parity.md#comparing-the-ideal-contributions) with the frequencies of each visible string multiplied by $`p_i(z)`$ up to $`O(\tau)`$. No division by a small part is needed in the frequency estimate.

A weighted sum of centered errors with coefficients $`p_i(z)`$ can be handled by assigning each root to one random bin $i$ with just those probabilities. Do this independently before the high data, also independently of all the support freezes. The expectation of the disjoint-bin expression gives the weighted one. For every absolute-value, supremum or maximum over two reports used as an upper bound below, take it **inside** this expectation by convexity. In particular there is no union over possible partitions. Contracting a pair of Fourier rows after taking absolute values costs at most one by their unit norms. The remaining number of visible terms is bounded in terms of $h$. Thus a uniform bound on the sum of absolute bin errors for one exterior profile applies also to the full correction, allowing either report at each bin. For clarity, all simultaneous estimates for the random assignment are used in expectation, with the exceptional probability charged against bounded raw scores.

## Mean square over bins

Write $`n_i`$ for the size of bin $i$ and leave empty bins at zero. For one of the diagonal or marked functions define

```math
       X_i=\frac1{\sqrt{n_i}}\sum_{z\text{ in bin }i}
            \big(G_{z,i}(H(z))-\mathbb E G_{z,i}(H(z))\big).
```

We use the same notation for diagonal functions with no part dependence. Set $`c=1`$ for those functions and $`c=1/k`$ for marked differences. The profile parameter $W$ sums minority fractions over unmarked groups. When a group receives exactly one visit, its moment there contributes the mean sign in that group. The [singleton estimate](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#a-bounded-test-for-a-sparse-part) and Cauchy with the marked fourth norm give

```math
                     \|G_{z,i}\|_2\le C_h c\exp(-\gamma W)
```

for an absolute $`\gamma\gt0`$. Explicitly, under independent Poisson counts with mean $`r/M`$, retain just the half of the groups carrying at least half the minority weight. The simultaneous singleton factors to the fourth power have expectation at most $`\exp(-\Omega(W))`$. Conditioning on total count $r$ costs a constant, by using the maximum mass of the omitted half relative to the mass of the whole count at $r$. The same estimate applies to a pure mask without the marked factor.

For proof of the needed tail, let $`p=\lfloor T/2\rfloor=\Theta(k)`$. The expectation of any polynomial in the centered sums of degree through $`2p`$ agrees with that for fully independent roots. If $`n_i\ge n_0`$, bounded-variable Bernstein moments give

```math
     \|X_i\|_{2j}\le C_h\sqrt j\,v,\quad
     v=c e^{-\gamma W}+\sqrt{k/n_0},\qquad 1\le j\le p.
```

This uses a variance term and the linear term $`C j/\sqrt{n_0}`$. For example, expand each exponential in the independent case, retaining the variance bound on all terms beyond the first using boundedness. The resulting tail is at most $`2\exp(-c_h\min(x^2/(c^2 e^{-2\gamma W}),x\sqrt{n_0}))`$ at level $x$, giving the displayed moment by integration. One may always use $`v=1`$ instead by the bounded sum estimate.

For any fixed set $J$ of the relevant bins,

```math
          \left\|\sum_{i\in J} X_i^2\right\|_p
                  \le C_h v^2(|J|+p).                                  \qquad (5)
```

Indeed the moments of one square are bounded by $`j!(C_h v^2)^j`$. In the multinomial expansion the factorials cancel. The remaining factor $`p!\binom{|J|+p-1}p`$ is at most $`(|J|+p)^p`$. This works also for nonidentical laws in the bins.

Here are the uniformity details. Through any fixed support and freeze, the count for $`j\le W\lt j+1`$, including all orientations, choices of support, tables and marked group counts, is at most $`\exp(C_h k\log(j+2))`$. Sum the integer minorities through $`(j+1)L`$, then use stars and bars. The total over all profiles is at most $`\exp(C_h k\log k)`$. Use the estimates after integration over the individual freezes. In what follows each tail can be made at most $`m^{-6}`$ after the required unions.

1. If $`B\le\sqrt m`$, discard bins of size below $m$ at total cost $`Bm/N=o(\sigma)`$. In (5) take $`n_0=m`$. Markov permits multiplication by $`C_h'(j+2)^{A_h}`$ with sufficiently large fixed constants. Thus for the retained bins the sum in (5) is $`O_h(c^2(B+k))`$, uniformly. For $`W\ge W_0`$ its ratio to $`c^2(B+k)`$ is arbitrarily small by taking $`W_0`$ large and then $k$ large. The same calculation for a specified subset uses $`|J|+k`$ instead.
2. If $`B\gt\sqrt m`$, keep even the tiny bins. Now the sum in (5) is at most the sum of the individual variances plus $`B^{3/4}`$ simultaneously. Indeed for independent roots the centered squares have factorial moment bounds with an absolute scale by the choice $`v=1`$. In the even moment expansion of order $`p'\le p`$ comparable to $k$, singleton indices vanish. There are at most $`B^{p'/2} (C p')^{2p'}`$ in the resulting moment bound by grouping used indices and their positive multiplicities. Transfer the moment back and apply Markov. Failure $`\exp(-\Omega(k^2))`$ suffices. This also proves the subset estimate with the same additive error, for any specified subset, such as all bins above a prescribed size.

By Cauchy the mean absolute cost on the full root set is bounded by

```math
   \frac1N\sum_i \sqrt{n_i}|X_i|
       \le \sqrt{\frac{\sum_i X_i^2}{N}}.
```

This gives $`O_h(\sqrt{(B+k)/N})`$ for pure deviations and $`o_h(\sqrt{(B+k)/N})`$ for marked deviations, including the discarded mass. This step uses only one centered profile at a time for all bins, allowing both profiles in the two-report maximum.

## When to discard the correction

Let $`\eta=\sqrt{(k+B)/N}`$, and let $I$ be the fresh-list mean of the actually selected pure report. Its negative part is at most $`m^{-5}`$. The preceding inequalities give

```math
             \mathbb E S_{\rm act}\ge
            \mathbb E I-O_h(\eta)-O_h(\mathbb E|I|/k).
```

Indeed the mean of the pure report with actual bin weights has mean term exactly $`\mathbb E I`$. Even if the choice depends on all the data, its fluctuation is bounded by summing the absolute bin errors of the two reports. The same argument applies to the centered marked difference, leaving its displayed relative mean cost. This proves the order upper bound. Whenever $`U\ge-O(\eta)`$, it also gives $`\mathbb E|I|=O_h(\eta)`$. Thus the actual correction term has mean $`o_h(\eta)`$ in this case. The fresh score differs in expectation from $`\mathbb E I`$ by $`O_h(\sigma+\mathbb E|I|/k)`$ using [the uniform same-tape comparison](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines), also valid at the actual early readings. This proves the stated contrast bound. To upper bound a positive genuine optimum we can henceforth use only the pure part. Preserve the original **selection** even if it was based on corrected results.

## Transferring the two-report maximum

Suppose $`B/k\to\infty`$. After the disjoint-bin reduction use convexity to replace each pure report by one diagonal profile. This works because optimizing over replies takes a maximum of linear expressions in the two complete tables after the low averaging. We claim that, simultaneously for each such pair, the empirical negative minimum of the two bin averages, weighted by $`n_i/N`$, is bounded by its independent-root expectation plus $`o(1/\sqrt D)`$. We only need the upper direction.

First keep profiles of bounded $W$. For a general profile beyond the bound, temporarily replace its contribution at every root by its fresh constant. By (5) and its consequences the empirical absolute error costs at most $`\epsilon/\sqrt D`$ for any fixed $`\epsilon\gt0`$ by taking the bound sufficiently large. Under independence the variance bound gives the same conclusion. This also holds for a pair with one such constant contribution. The constant can be discretized to mesh $`m^{-3}`$. Thus there are only $`\exp(O_{\epsilon,h}(k))`$ tests. All the errors below can have arbitrarily small fixed coefficients before taking the limit.

Write the bin sign sums as $`n_i a+\sqrt{n_i}X_i`$ and $`n_i b+\sqrt{n_i}Y_i`$, with $`a,b`$ the respective ideal means. For a nonempty bin set $`c_i=\sqrt{n_i}(a-b)/2`$ and use

```math
       T_i=-\frac{X_i+Y_i}{2}
                 +\left|c_i+\frac{X_i-Y_i}{2}\right|-|c_i|.
```

The contribution in excess of the constant negative minimum, multiplied by $`\sqrt D`$, is the average of $`\sqrt{n_i/D}\,T_i`$ over $B$ bins, giving zero to empty bins. Always $`|T_i|\le |X_i|+|Y_i|`$. For a large fixed cutoff $`L_0`$, there are at most $`B/L_0`$ bins with $`n_i\gt L_0D`$. By the subset bound in (5), their empirical contribution on this scale is $`O(1/\sqrt{L_0})+o(1)`$, using $`\sum n_i/D=B`$ and Cauchy. For bounded profiles use $`v=1`$ in (5) with a sufficiently large fixed Markov constant and no discarded bins. The independent mean on those bins has the same bound by the variance estimate. Keep the other weighted variables, replacing the discarded ones by zero. They have empirical mean square bounded by a constant depending on the cutoff and profile bound.

For a real shift $c$ there is a polynomial majorant of $`|c+x|-|c|`$ of degree depending only on a fixed accuracy, with arbitrarily small excess in mean and bounded second moment for every normalized centered bounded sum $x$ as above. Uniformity in $c$ matters here. To verify it use

```math
         \frac2\pi\int_0^\infty
             \frac{\cos(tc)-\cos(t(c+x))}{t^2}\,dt=|c+x|-|c|.
```

This is the same integral by parts as for the smooth decision. Cut at a large constant $`\lambda`$ and add $`4/(\pi\lambda)`$ to pay for the tail. Expand the second cosine in $x$ through degree $`l-1`$ for a sufficiently large fixed even $l$. Its linear term is integrable at zero for each $c$. Add $`2\lambda^{l-1}x^l/((l-1)l!)`$ to pay for the integrated remainder. The added term has arbitrarily small second norm as $l$ grows for fixed $`\lambda`$, since $`\|x\|_{2l}\le C\sqrt l`$. This gives the majorant and its second moment bound by comparison with the original function. Apply it inside each retained weighted term, including the linear part exactly. The error in independent mean can thus be made less than $`\epsilon`$ in each bin.

Subtract from each actual weighted term its independent expectation. Suppose the average is above $`4\epsilon`$. Randomly partition the $B$ bin indices into $p$ equal groups, taking $p$ a power of two comparable to $`k/l`$ with $`2lp\le T`$. The conditional mean square displacement of the group averages from the sample average is $`O_{\epsilon,L_0}(p/B)`$, by sampling without replacement and the empirical second moment bound. Hence with probability at least one half, at least half the groups have average above $`3\epsilon`$, by Markov and [manyGroups](../lean/GroupsOfRootBinAverages.lean). Their centered polynomial majorants then have group average above $`2\epsilon`$.

For any fixed grouping and fixed half of its groups take the product of the **squared** centered polynomial averages on that half. Its degree in the root variables is at most $`2lp`$. Thus its expectation transfers exactly and factors across the chosen groups in the independent experiment. Each factor costs $`O_{\epsilon,L_0}(p/B)`$ by centering and the bounded second moments. Markov and a union over the subsets of groups therefore bound the original bad probability, outside the second moment failure, by

```math
                 2\cdot 2^p(C_{\epsilon,L_0}p/B)^{p/2}
                         =\exp(-\omega(k)).
```

This pays for the full test list even for arbitrarily slow divergence of $`B/k`$. We did not apply independence to the nonlinear bin decisions. The random grouping here is a proof device independent of the data, and the union is over subsets of groups, not over possible partitions of roots. This proves the claim.

## The sharp constant on unequal bins

In the independent experiment at each root the two low expectations are $`p_H(f_H,g_H)`$. These are conditional expectations of signs on distinct visits multiplied by the conditional distinctness probability. Use arbitrary bounded values on the zero-probability cases. We have $`\mathbb E_H|p_H-e|=O(k^{-1/2})`$ by the [single-visit resampling estimate](when-choosing-the-larger-contrast-loses-on-the-real-pair.md#the-information-left-at-a-root). An uncentered use of this error would be too large.

Couple each list $H$ to a list $`H'`$ of density $`p_H/e`$ relative to its law by keeping the common mass. Independently at every root, replace the pair by $`e(f_{H'},g_{H'})`$. The two errors have mean zero separately, by the choice of density. The squared norm cost per coordinate is $`O(k^{-1/2})`$ in expectation, since the chance of not matching is $`\mathbb E|p_H-e|/(2e)`$ and on matches use [tilt](../lean/GroupsOfRootBinAverages.lean). Thus the average error of the maximum in a bin of size $i$ is $`O(k^{-1/4}/\sqrt i)`$. Weighting the bins costs only $`O(k^{-1/4}/\sqrt D)`$.

Use Jensen within each root to replace the conditional signs by realized signs **from the same distinct list**. This gives independent pairs from root to root. Each sign mean and their product mean are at least $`-O(m^{-5})`$, by the even Krawtchouk bound applied to the two masks and their sum. The [symmetric step argument](when-choosing-the-larger-contrast-loses-on-the-real-pair.md#the-optimum-from-a-partial-root) now bounds the normalized negative minimum for $i$ roots by $`u_i+O(m^{-5})`$. The tiny negative errors cost no factor of $i$ since the sums are normalized. In detail the absolute mean of the half-difference is at most the half-sum of the two means plus $`O(m^{-5})`$, and reducing a possible excess of the symmetric mismatch above one half costs at most that excess by coupling.

Put $`v(i)=i u_i`$, with $`v(0)=0`$. We have $`v(i+1)-v(i)=u_i/2`$ by the consecutive binomial ratio. The increments decrease, so

```math
             \sum_{j=1}^B v(n_j)\le B v(D).
```

See [step, supportingLine and equalLoads](../lean/GroupsOfRootBinAverages.lean). This finishes the uniform upper bound with additive $`o(1/\sqrt D)`$, hence relative $`o(1)`$. It permits every measured fibre assignment of the retained values. It still requires the choice of the retained information before the late draw.

## Signed control and scope

The [replay](../experiments/one_choice_from_a_retained_bin_after_the_public_coefficients.py) uses the earlier $37$-position odd old equations and the unaltered eight-root array. The initial word is obtained locally by the parity calculation on those clauses. The retained value has one, two, four or eight options. The reader recovers the grouping from shuffled signed rows. For the same $32$ old variants it uses all $2520$ ordered balanced pairs with balanced difference. There are $256$ overflow slots out of $`2^{32}`$, and the inner choice uses $`2^{22}`$ slots, integrating the entire decision. The program separately checks both sides of its decision boundary for all $`4\cdot32\cdot2520`$ comparisons at physical positions.

Here the bandwidth is four and the Taylor calculation uses $32$ terms with rational approximations to the scale. The signs are measured on the actual printed keys. None has a repeated hit. With eight retained values the genuine gain and contrast are respectively $`672143647149/2199023255552`$ and $`23810800504413/70368744177664`$. With two retained values they are $`14144758278183/140737488355328`$ and $`44417269425633/562949953421312`$. With only one possible retained value the genuine gain is $`2074417576933/35184372088832`$ and the contrast is exactly zero. The chosen physical word pair passes all $`5118749`$ original clauses. These finite numbers check the signed rule and normalization. The simple source and small high matrix do not establish the asymptotic estimate.

```sh
python3.13 -B experiments/one_choice_from_a_retained_bin_after_the_public_coefficients.py
```

The [Lean file](../lean/GroupsOfRootBinAverages.lean) checks the finite scalar and summation steps indicated above. The smoothing, independence, simultaneous bounds, acquisition scope and reduction to disjoint bins are mathematical arguments. A reader using arbitrary late access to the original old clauses, or even transmitting a different number of bits, has a different cost model.
