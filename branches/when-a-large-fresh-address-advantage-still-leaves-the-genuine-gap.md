# When a large fresh address advantage still leaves the genuine gap

December 17, 2026. BIAS, family 947, r1882.

**Even the promise of a very good publicly findable parity at a fresh address can be added to the sufficient side of the genuine-pair test.** At $`c=1`$ one can promise advantage of order $`k/m`$ for a parity and of order $`1/k`$ for a parity with two additional inputs. On an efficient supply of such fixed prints we can also price the optimal fresh strategy to within $`O_h(\sqrt{k}/m)`$. A guarantee of a sufficiently large constant times $`\sqrt{k}/m`$ on the **actual** word pair, just on a publicly recognizable restriction, would still imply $`\mathrm{NP}=\mathrm{RP}`$. No such genuine guarantee is proved here.

## The three quantities

Use the [signed odd-power source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with the [grouping and weight checks](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights). Keep its notation

```math
 m=2^k,\quad N=m^2,\quad r=2k,\quad k^2\le d\lt 2k^2,\quad
 M L=d,\quad 512k\le M\lt1024k,\quad \sigma=\sqrt{k}/m.
```

Use the [fixed part](when-renaming-only-the-old-clauses-recovers-the-word.md#fixed-data-and-conclusion) including all physical measurements. Temporarily erase just the old clauses. There are $`m^{26}`$ keys, each giving a formal pair. In generating coordinates these keys are the high root $z$ and the first $`24k`$ suffix bits, with remaining suffix zero. Use $V$ for keys with all $r$ indices distinct. Require both latent endpoints nonzero on $V$. Use the full layout, rank and packet hypotheses there, so these pairs and the invariant positions can be read in polynomial time. A displacement of the old word at a fixed key fixes each invariant position and adds the same bits to the two words at all other positions.

An invariant corrected cut can have an arbitrary linear part on the whole print. Its Boolean table uses at most $h$ invariant physical names. We use probability of separation, with independent reader coins where applicable.

* $`F_h`$ is maximum success at a uniform key in $V$. The cut is chosen **before** the key. A deterministic cut attains this maximum.
* $`G_h`$ is the maximum, over common mixtures of those same cuts, of the minimum success on $V$. The mixture can use the whole fixed part. No computation bound applies to either optimum.
* A promised-floor reader may see the old clauses as well and use **any** $h$ names in its table. It is tested at the single genuine pair of the input.

For the first two quantities, the separation bit is independent of the old representative at the given key. Writing zero at failed distinctness, a uniform valid-key mean success $p$ gives signed score $`(|V|/m^{26})(1-2p)`$ on the erased table. The explicit fresh successes below use only late array cells and one recomputed power bit. For those cuts this is exactly the [matched substitute](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines) with one reserved chain per bit. The upper bounds on fresh success below will also apply directly to matched substitutions with arbitrary early tap values, even in cases where the two evaluations have different interpretations.

## Result

There are polynomial-time samplable fixed parts, independent of the old formula, at an unbounded sequence of $k$ with bounded consecutive ratios. With probability tending to one all the stated checks pass, $`|V|/m^{26}=\Omega(1)`$, and for each fixed $h$

```math
 \begin{aligned}
 G_h &= \tfrac12+\Theta_h(\sigma),\\[0pt]
 F_0=F_1 &= \tfrac12+\frac{2^a}{2m}+O(\sigma),\\[0pt]
 F_h &= F_0+\tfrac12 D_{h-1}+O_h(\sigma) \quad (h\ge2),\\[0pt]
 D_j &= \frac{2jr}{d}+O_j(k^{-2}) \quad (j\text{ fixed}).
 \end{aligned} \qquad (1)
```

Here $`2^a=\Theta(k)`$ is specified below and $`D_j`$ is the **computed fraction** on $V$ where a parity of at most $j$ diagonal cells changes, maximized over those parities. Use the computed fraction in the third line. The fourth line alone has too large an error to substitute there. Unrestricted computation of the two optima is unnecessary to get the fresh bounds. The upper and lower comparisons apply to the same printed clauses. All the upper estimates on fresh means even allow arbitrary common choices of old representatives, one per key, and arbitrary physical taps.

For a precise promise usable in the implication, include the ordinary [fixed part tests](when-renaming-only-the-old-clauses-recovers-the-word.md#the-packet-test). Search over parities on whole public groups. Require that some such parity

1. has fresh separation at least $`1/2+k/(256m)`$, and
2. with one additional product of an invariant common bit or its complement and a diagonal bit has fresh separation at least $`1/2+1/(2k)`$.

Here a common bit agrees between the two words at each valid key, with no restriction on how its value varies across keys. Try all candidates using the erased table. All loops are polynomial in the actual arity, in particular $`2^M\le m^{1024}`$. One may also require these checks on both sides of the same old-clause comparison, since they concern the fixed part alone. The test is publicly computable **on the given layout promise**. There is no test here for uniqueness of an arbitrary old input.

If a uniform polynomial-time reader with fixed $h$ has genuine success $`1/2+B_h\sigma`$ for a sufficiently large constant $`B_h`$ on every such promised signed input of sufficiently large size, [the fixed-part conversion](when-renaming-only-the-old-clauses-recovers-the-word.md#fixed-data-and-conclusion) gives $`\mathrm{NP}=\mathrm{RP}`$. In fact choose a rational floor slightly below this bound, still exceeding the upper bound for $`G_h`$ by an inverse polynomial. At a good fixed part the alternative common law then fails the value test by (1). The conversion gives a verified old word. Old clauses may be arbitrarily renamed and complemented, with all measurements and later wiring held fixed. A uniform such initial complement hits $V$ with probability bounded below. Generating the usual private core and checking witnesses absorbs the promise failures as in the [search reduction](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). The bounded ratio of successive $k$ permits padding a unique trial with forced bits at polynomial cost. No inference from a real advantage averaged over a mixture of successful and failed promise checks is needed.

This restriction concerns the **sufficient** guarantee. The ordinary [public equal-gain law](one-public-parity-law-with-equal-gain-at-every-legal-address.md) still gives the lower bound for $`G_h`$. A further improvement of a fresh score alone would leave the actual-pair premise outstanding.

## Sampling the fixed part

Let $a$ grow through integers, set $`k=64a\lfloor 2^a/a\rfloor`$ and $`b=2k`$. Then $a$ divides $k$, and $`2^a+1\lt T`$ eventually for the available odd-power cap $`T=2^{\lfloor\log_2(k/16)\rfloor}`$. On the field of size $N$ use

```math
 \phi(z)=\pm(-1)^{\mathrm{Tr}(z^{2^a+1})},
 \qquad \mathbb E_z\phi(z)=-\epsilon,\qquad
 \epsilon=2^a/m.                                                   \qquad (2)
```

Here $`\mathrm{Tr}`$ is the absolute binary trace. This is the classical rank calculation for a quadratic form, for example [Klapper's theorem as stated in Podestá and Videla, Theorem 2.3(a)](https://inmabb.criba.edu.ar/revuma/pdf/v62n1/v62n1a15.pdf#page=5), with coefficient one and even quotient $`2k/a`$. Directly, the polar radical consists of $u$ with $`u^{2^a}+u^{2^{b-a}}=0`$ by the trace pairing. Raising to $`2^a`$ gives the subfield of size $`2^{2a}`$. The quadratic form vanishes there since the norm to the field of size $`2^a`$ has zero absolute trace taken from the big field. Squaring the normalized character sum and averaging differences kills all terms off this radical and gives $`2^{2a}/N`$. Take the sign by enumeration. Choose a binary basis in which the trace is one coordinate. The bit indicating $`\phi=+1`$ is an actual power position or its complement. It is invariant on the fixed part. This uses no extra observation of a protected sum.

Partition the $M$ groups equally by the first two label bits into classes $`0,1,2,3`$. Write $`\theta`$ for the diagonal mask of the first class, containing a quarter of the sites. Distribute $r$ steps among types $`j=1,2,3`$ with even counts $`r_j`$ differing by at most two. In the **base law** a step of type $j$ independently picks class zero or class $j$ with equal probabilities, then a uniform group of that class, then a uniform site within the group. Write $v$ for the toggle and $E$ for distinct sites. The character $`\chi_\theta(v)=(-1)^{\theta\cdot v}`$ is the sign of the number of choices of class zero, even with repeated sites.

Generate the actual high labels with this group law at each root, **conditioned** on

```math
                         \chi_\theta(v)=\phi(z).                      \qquad (3)
```

Implement all but the last class-choice bit by independent affine forms on the odd-power chart. The last bit follows by the binary sum and (2). Either bit of its group prefix is a constant or a class-choice bit with optional complement. Generate every within-class group bit by independent affine forms. These are allowed rows of the original high matrix. By the [independence of the power columns](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator), lists at distinct roots are independent through order $T$, with the indicated marginals. Each conditioning event costs a factor of two. Use the original random late protection and low labels, including the full share counts, pads and polynomial lengths, independent of the earlier layout as before. No power representing (3) is inserted after revealing an intermediate share.

The purpose of using different step types is the public balanced-mask test. Imposing the larger bias on a balanced character itself could put too much mass on one test row. The estimates below check all balanced rows on the same fixed print.

## The ordinary list conditions

For any $`s=1,2,3`$ distinct roots, cancellation of the high vectors requires some pairing of their $`w=rs`$ step positions with matching groups. In the base law the probability is at most $`w^{w/2}(2/M)^{w/2}`$. Multiply by $`2^s N^s`$ for conditioning and choice of roots. This tends to zero even at $`w=6k`$. The chance some root uses at most $k$ groups is at most

```math
               2N\binom Mk(2k/M)^{2k}=o(1).
```

The original [free suffix collision argument](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator) now applies verbatim. It uses only occupied groups and independent low choices at two distinct addresses, at cost $`N L^{k/2}(2^{-f}+L^{-k})`$ for $f$ free suffix positions. On the measured keys, the [fixed-part rank and packet argument](when-renaming-only-the-old-clauses-recovers-the-word.md#availability) uses the same occupancy check, including collision probability at most $`L^{-k}`$ per two keys. The chance any measured endpoint vanishes is at most $`2m^{26}2^{-d}`$.

We will check the public grouping by its stronger affine span condition. First we need a distinctness estimate.

## Signed products with distinct sites

Let $`S_j`$ be the $`d/2`$ sites of classes $0$ and $j$. For a diagonal mask $P$ define

```math
 b_j(P)=\frac{2}{d}\sum_{x\in S_j}(-1)^{P_x},\qquad
 I(P)=\mathbb E_{\rm base}{\bf1}_E\chi_P(v),\qquad
 Z(P)=\prod_j \max(\eta,|b_j(P)|)^{r_j},\qquad \eta=1/64.
```

Uniformly in $P$, for fixed constants $`c_0,C_0\gt0`$ and all sufficiently large $k$,

```math
              c_0 Z(P)-C_0m^{-4}\ \le\ I(P)\ \le\ C_0 Z(P).         \qquad (4)
```

In particular $`p_*=\Pr_{\rm base}(E)=I(0)=\Omega(1)`$ and $`I(\theta)=O(m^{-4})`$. We give the details because sampling with replacement, dropping the failed keys, or treating all the steps as interchangeable in this calculation could give a false scale.

For a given hit tuple sum the signs of all permutations preserving that tuple. This is precisely its indicator of distinctness. Interchange sum and expectation. For a cycle of length $`s\ge2`$, all its indices must agree. Its signed weight in absolute value is at most $`(2/d)^{s-1}`$. A singleton contributes its mean $`b_j(P)`$. Divide the bound by $`Z(P)`$ and charge a factor at most $`\eta^{-1}`$ per point on nontrivial cycles. Since $`s\le2(s-1)`$, the total is at most

```math
          \prod_{i=0}^{r-1}(1+2i/(d\eta^2))=O_\eta(1),
```

by insertion into cycles. If any $`|b_j(P)|\lt\eta`$, then $`Z(P)\le\eta^{\min r_j}=O(m^{-4})`$ and we are done.

Otherwise divide by the actual product of the singleton means. This equals $`Z(P)`$ since each type has even multiplicity. Marking a cycle of length at least three costs at most

```math
                O_\eta(1)\sum_{s\ge3} r^s(2/d)^{s-1}\eta^{-s}
                 =O_\eta(k^{-1}).
```

The remaining sum is over disjoint transpositions. Write $`-t_{ij}`$ for a transposition's normalized signed factor, using step indices here. Then $`|t_{ij}|\le2/(d\eta^2)`$. In $`\exp(-\sum_{i\lt j} t_{ij})`$ the disjoint terms agree exactly with that sum. For all other terms, mark two intersecting factors, allowing equality. Their absolute contribution is at most $`O_\eta(r^3/d^2)\exp(\sum|t_{ij}|)=O_\eta(1/k)`$. The real exponential is bounded below by a positive constant. This proves (4).

We also use the absolute upper estimate when a fixed set $U$ of at most $`4h`$ sites is exposed. After a specified pattern of distinct ordered hits to $U$, remaining steps are individually uniform off $U$ in their respective supports, before requiring distinctness among them. Apply the same cycle bound to the remaining steps with $`2/d`$ replaced by $`1/(d/2-|U|)`$. Deleting at most $`4h`$ factors and changing the other means by $`O_h(1/d)`$ costs at most a constant relative to the clipped product $`Z(P)`$, for **any** extension of an outside mask to $U$. This upper bound requires no evenness of the remaining multiplicities.

## Affine span on the free suffix

Two sites in the same group can be swapped without affecting (3). In the base law, conditional on $E$, hitting one named site has probability $`\Theta(1/k)`$ and hitting both costs $`O(1/k^2)`$. To see the first estimate, fix one step at the site in a compatible type. All other steps can avoid it and each other with probability at least $`\prod_{i=1}^{r-1}(1-2i/d)=\Omega(1)`$. These events on distinct choices of the step are disjoint. The upper estimates follow by a union bound. Both signs of (3) have asymptotically half the roots, so the expected probability, averaged across roots, of $E$ and exactly one such hit remains $`\Omega(1/k)`$.

For a mask constant on groups let $`x_i`$ be its mean sign on class $i$. Set

```math
       A=\prod_{j=1}^3((x_0+x_j)/2)^{r_j},\qquad
       B=\prod_{j=1}^3((x_j-x_0)/2)^{r_j}.
```

Both are nonnegative. Ignoring distinctness, its mean given (3) is $`A+\phi(z)B`$, by multiplying by $`1+\phi(z)\chi_\theta`$. For span we need **retained** keys. If the mask is nonconstant, there are two sites of opposite sign in some $`S_j`$, since all these supports intersect on class zero. Exchange just these two sites on a tuple where exactly one is hit and the hit is by a step of type $j$. In the base experiment this is measure preserving, with probability $`\Omega(1/k)`$ for that event by the preceding argument. It interchanges the two answers and keeps $E$. It may change the planted character, which is why we average over roots first. Each answer jointly with $E$ therefore has probability $`\Omega(1/k)`$ after averaging the conditioned laws.

Apply the [bounded independence estimate](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) at order $T$ to the fresh-low probabilities as functions of the high lists. Failure $`2^{-\Omega(k^2)}`$ absorbs all pairs within groups and all $`2^M`$ group masks. Each same-group pair has a root at which the same-group exchange event has probability $`\Omega(1/k)`$. It gives both answers at that **one** root for every mask separating the two. For a nonconstant group mask each answer has a root with this order of mass. Sampling the full free suffix and avoiding zero endpoints now costs failure $`O(2^{d+b}k^4 2^{-2f})`$ by [the original order-four argument](one-public-parity-law-with-equal-gain-at-every-legal-address.md#a-span-check-on-the-generated-prints). Hence the grouping is recovered exactly, and the full usable changes affinely span the even subspace.

## The public weights still pass

Use the [same public test](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights). In this section $j$ denotes its power parameter, with $`j\le \sqrt d/512`$ and $`4j+2\le T`$ eventually. For a balanced mask we have $`\sum_{i=0}^3 x_i=0`$. The bounds

```math
                  \sum_{i=1}^3 |x_0+x_i|\le2,\qquad
                  \sum_{i=1}^3 |x_i-x_0|\le4
```

follow by taking all eight sign combinations and using $`|x_i|\le1`$. Thus by the arithmetic and geometric means inequality, factoring out the least of the three even multiplicities and using $`3\min_i r_i\ge2k-4`$, every balanced mask has absolute one-root mean at most

```math
                A+B\le u=2(2/3)^{2k-4}.
```

For a product of two independently sampled uniform balanced masks the expected $`A+B`$ is at most

```math
                   2(M+1)(4k/M)^k\le 2(M+1)m^{-7}.                  \qquad (5)
```

Indeed fix the first mask and remove the balance condition on the second at a factor at most $`M+1`$. Each of the six means in the products is a normalized sum of $`M/2`$ independent fair signs, some sign-flipped. Hölder with powers $`2k/r_i`$ reduces to their $`2k`$-th moments. Pairing positions bounds each by $`(2k/(M/2))^k`$.

Write $`R=\sqrt{Nj}`$, $S$ for a sum of the $N$ root signs, $`W=(R-S)^{2j}`$, $`\lambda=\mathbb E_0 W`$, where subscript zero denotes independent fair signs. Put $`w=W/\lambda`$, let $`X_i`$ be the sign at root $i$, and let $`t=\mathbb E_0 X_i w`$. The fair-sign part of the public proof, including $`-t\ge R/(48N)`$, is unchanged. We must show that with high probability the average of $w$ on the balanced masks is at most two and the vector of corresponding averages of $`X_i w`$ is within Euclidean distance one of the constant vector $t$.

The first and second moments of these averages can be evaluated using independent roots with the same marginals, because total degree is at most $`4j+2`$. For a fixed mask let $`D=\prod_i(1+\mu_i X_i)`$ relative to fair signs, with $`|\mu_i|\le u`$ its actual one-root means. Two estimates suffice.

* $`\|D-1\|_4=O(\sqrt N u)`$. Indeed put $`y_i=\mu_i^2`$. The fourth power of the norm is $`\prod(1+6y_i+y_i^2)-4\prod(1+3y_i)+6\prod(1+y_i)-3`$. Constant and linear terms cancel, and the remainder is $`O((\sum y_i)^2)`$ since $`Nu^2=o(1)`$.
* $`\mathbb E_0 w^4\le2^{20j+1}`$. Use $`\lambda\ge R^{2j}`$, the elementary bound for $`|R-S|^{8j}`$ by $`2^{8j}(R^{8j}+S^{8j})`$, and the fair-sign pairing estimate $`\mathbb E_0 S^{8j}\le(8jN)^{4j}`$.

For the mean errors of the constant coefficient and all $N$ first coefficients together, use Bessel on $`(D-1)w`$. Their total squared norm is at most $`\|(D-1)w\|_2^2=O(Nu^2 2^{10j})=o(1)`$. Averaging the coefficient vectors preserves this bound. Bounding one coefficient at a time here would lose a needed factor $N$.

For the variance fix two balanced masks. Under independent roots, center and normalize each of the two signs at each root. Products over subsets give orthonormal bases of the two marginal spaces. The cross moments vanish between different subsets and on the same nonempty subset are products of the individual correlations. In absolute value they are bounded by

```math
              (A'+B'+u^2)/(1-u^2),
```

using $`A',B'`$ for the product mask, since each factor has magnitude at most one. By Cauchy–Schwarz the covariance of the two evaluations of $w$, or of $`X_i w`$, is bounded by this number times $`O(2^{10j})`$. Here each second moment is at most $`\|D\|_2\|w\|_4^2`$. The summed variance of the balanced averages is thus

```math
       O\big((N+1) 2^{10j}((M+1)m^{-7}+u^2)\big)=o(1)
```

by (5) and $`j\le\sqrt2 k/512`$. This includes equal masks. Markov's inequality on the squared error proves both checks with probability tending to one. The four classes need no public labels for this computation.

## Comparing a fixed draw with the base law

We next prove simultaneous statements, allowing the cut to be selected after seeing the whole print. Write $`\mathcal Z_+`$ and $`\mathcal Z_-`$ for the two root sets of $`\phi`$. Both have size at least $`N/3`$ eventually. We can work on either set, or the whole table. All signed means for now include the factor $`{\bf1}_E`$ and use the unconditioned denominator of that set times the measured suffix size.

For the upper bound on $`G_h`$ use canonical fixed representatives, chosen in generating coordinates from the measured key and the affine measurements alone, before any late draw. Each invariant-law value applies on these representatives. Fix a correction packet of size at most $h$. Freeze the visible polynomials as in the [low comparison](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels), with at most $`4h`$ visible sites $U$. This argument uses only the individual high sums and freedom of the unmarked shares **given** the high matrix. Those unmarked shares can still be chosen as the dependent ones. The freeze is independent of the high matrix. At one address the conditional correction sign averaged over the remaining noise

* is bounded by one,
* may depend on the ordered hits to $U$, but otherwise sees no part of the list, and
* equals one if none of these sites is touched.

It is independent of the outside initial bits, which are uniform. All common parts of the linear form cancel. The actual averages over measured suffixes are within $`O_h(k^6 m^{-12})`$ of their fresh low averages, uniformly over these tests for each root. The same tolerance applies to the empirical frequencies of any fixed string of initial visible bits at each root, compared to uniform. This latter assertion concerns the initial polynomials themselves, before freezing. These are the order $`2k^4`$ estimates with $`m^{24}`$ samples from the low comparison. They also hold for an arbitrary Boolean table **only on array cells** with a linear form, viewed together as one function of the latent endpoint. The additional tests have polynomial support cost and a bounded number of table entries for fixed $h$.

We verify the required change in the [high comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences). For fixed visible initial string, its change, and outside Fourier mask, its equation (3) still factors the fresh-low coefficient over groups not meeting $U$. Indeed, conditional on the high list, the low sites remain uniform and the ordered visible hits are included in the untouched factor. The same finite differences and rounded count profiles apply. To average on either subset multiply its root tests by the corresponding deterministic indicators and keep the denominator $N$ before rescaling. Lists are independent through order $T$ with potentially different means.

Here are the details needed for [the singleton saving](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#a-saving-from-singly-occupied-groups). Use its notation $u$ for the total finite-difference order, $`B_0`$ for the lower end of a rounded minority bin, and $`\delta`$ for the small mesh parameter. One may pay a factor two in the second moment for (3) of the present note. Before that conditioning the number $J$ of steps falling on the at most $u$ groups charged by a difference has $`\mathbb E16^J\le\exp(30ru/M)`$ by independence across steps. Among uncharged ordinary groups take up to $`M/4`$ with largest rounded minority fractions. Those fractions sum to at least $`((1-\delta) B_0-u/2)/4`$.

Use **three** independent arrays of Poisson counts. For each type $j$ its array has mean $`2r_j/M`$ at every allowed group and zero elsewhere. Condition its sum to be $`r_j`$. Each array has at least half its mean off the selected groups. The three ratios of maximum remaining Poisson mass to conditioning probability are each bounded by a constant by the [same mode estimate](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#a-saving-from-singly-occupied-groups). Before conditioning, total counts at distinct selected groups are independent and all their means are bounded above and below by positive constants. Thus the expectation of the product of fourth powers of singleton factors is at most a constant times the exponential of a fixed negative multiple of the sum of the selected fractions. Cauchy–Schwarz with $`16^J`$ gives the required second-moment norm bound $`O(\exp(A_1u-\kappa B_0))`$ with $`\kappa\gt0`$ independent of small $`\delta`$.

For clarity, the finite differences of order $u$ carry envelope $`\binom ru`$. Keep orders up to a fixed small multiple of $k$ where this is at most $`m^{1/4}`$. The aggregate higher-order cost is $`o(\sigma)`$ by choosing the mesh parameter small. The [summation of the errors](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale) over $`\exp(O_h(k))`$ tests then gives $`O_h(\sigma)`$ simultaneously. Indeed its variance term is multiplied at most by $`\exp(4\delta e^{A_1} B_0)`$ absorbed by the singleton saving, and the envelope term after summation is $`O_h(km^{1/2}/N)`$. Exact profiles below the rounding threshold have envelope one. Contracting the exterior Fourier coefficients costs at most one per pair of visible strings by Cauchy–Schwarz. All assertions for each support hold after integrating its own freeze and taking the union across supports. Failure probability is $`o(1)`$.

Thus we may use the base experiment with density $`1+\phi(z)\chi_\theta(v)`$ on each indicated set at cost $`O_h(\sigma)`$. In particular

```math
       \Pr(E)=p_*+O(\sigma)
```

on each actual set, using (4) for $`\theta`$. For cuts using only array cells for their Boolean table, use also the ordinary uniform initial bits. A fixed Boolean sign $f$ on latent endpoints represents the cut, including all its linear array contributions. For a fully uniform initial string $x$ the conditional expectation of $`f(x)f(x+v)`$ is $`\sum_P \widehat f(P)^2\chi_P(v)`$. Hence their empirical signed mean on the whole table is

```math
            \sum_P \widehat f(P)^2\big(I(P)-\epsilon I(P+\theta)\big)
                      + O_h(\sigma).                                \qquad (6)
```

This includes all pure parities and arbitrary table functions on any fixed number of tags. Uniformity over printed choices follows from the preceding estimates. We do not union bound over arbitrary functions on $d$ bits.

## Why the common guarantee stays small

Average on $`\mathcal Z_+`$ only. Multiplication by $`1+\chi_\theta`$ means **adding** two contributions with identical table rule, one with the original linear form and one toggled by $`\theta`$. The observation rule off the supported lists may be taken from the same unmarked-share bijection. Its value there is immaterial since the two summands cancel.

For either summand use $f$ for the linear array part written as a sign of the latent endpoint. In the base law its mean without the table is, up to the low error,

```math
                     I_f=\sum_P\widehat f(P)^2 I(P).
```

In particular $`I_f\ge-C_0m^{-4}`$. To bound the change made by the table, fix the visible initial string $`\alpha`$ and its change $u$. Let $`g_\alpha(P)`$ now be the exterior Walsh coefficient of $f$ on that section, using $P$ for the outside mask. The table correction minus one vanishes off visible hits and is bounded by two. Conditioning on the full ordered pattern on $U$, the outside signed expectation with distinctness is bounded by the deleted-site estimate following (4). This is independent of the root and visible initial string. The total probability of patterns with any visible hit is at most $`2r|U|/d=O_h(1/k)`$. In the exterior sum use

```math
   2|g_\alpha(P)g_{\alpha+u}(P)|\le
                  g_\alpha(P)^2+g_{\alpha+u}(P)^2.
```

One can now average the right side over uniform $`\alpha`$ at cost $`O_h(k^6m^{-12})`$, since the pattern probabilities in the base experiment do not use $`\alpha`$, and the sums of squares are one. Either square averages to $`\sum_{T\subseteq U}\widehat f(P\cup T)^2`$. The deleted-site bound holds separately using every such extension. Thus the absolute **ideal** change is bounded by

```math
 O_h(1/k)\sum_P \widehat f(P)^2 Z(P)+O_h(k^6m^{-12})
 \ \le\ O_h(1/k)(I_f+C_0m^{-4})+O_h(k^6m^{-12}),                     \qquad (7)
```

using full masks again and (4). This is the relative argument from [charging a correction](charging-a-correction-against-the-same-printed-parity.md#comparing-the-ideal-contributions) for the three allowed supports, with the cost of non-interchangeable steps included.

For large $k$ the coefficient in (7) is less than one. Both summands with their tables therefore have signed mean bounded below by $`-O_h(m^{-4})`$ in the ideal comparison. Restoring the empirical errors and normalizing on $V$ among these positive roots gives success at most $`1/2+O_h(\sigma)`$. The same distribution on the keys works against all invariant cuts. It upper bounds $`G_h`$ by averaging, and (1)'s first line follows. In particular a large success under the uniform key distribution need not persist at the roots where the distinguished parity fails.

## Pricing the best fresh use of a fixed number of names

By (4), (6) and $`I(P+\theta)\le p_*`$, success for every tag-only table plus parity on $V$ is at most

```math
                  A_*+O_h(\sigma),\qquad A_*=\frac12+\frac{\epsilon}{2}.
```

The diagonal mask $`\theta`$ attains this accuracy. In fact adding **any** parity of a bounded number of diagonal entries to $`\theta`$ retains it. For such a small mask $S$, $`I(\theta+S)=O_h(m^{-4})`$ and $`I(S)=p_*+O_h(1/k)`$, by (4) and the probability of a hit to its support. Use $`\epsilon/k=O(1/m)`$. This proves the pure claim, also valid with one extra name since every one-bit table is affine.

We record the following comparison for any fixed $`q\ge1`$. Among arbitrary Boolean functions of at most $q$ array entries alone, maximum disagreement on $V$ equals $`D_q`$ for all sufficiently large good draws in our estimates. In particular the restriction in $`D_q`$ to **diagonal** sites costs nothing. Here are details resolving the possibility that overlapping off-diagonal entries or their nonlinearity improve the answer.

1. Use the base law given $E$ and uniform latent string. For functions on these entries the empirical disagreement on $V$ differs from this probability by $`O_q(\sigma)`$, uniformly. Indeed the event requires a hit in the involved sites, of probability $`O_q(1/k)`$. The term from the tilt $`-\epsilon\chi_\theta`$ in (6) therefore costs at most $`O_q(\epsilon/k)`$ for disagreement. Equivalently subtract the constant-sign equation and divide by twice the valid mass.
2. The chance of hitting a given class-zero site is $`\rho=(2r/d)(1+O(1/k))`$. For class $`j\ne0`$ replace $r$ by $`r_j`$. Fix one compatible step at this site. Relative to the unconditioned remaining distinctness probability, forbidding this site costs $`O(1/k)`$ by union bound and the constant lower bound on distinctness. Requiring the omitted step to avoid the remaining steps has the same order of cost. Summing the disjoint possibilities proves the estimate. Similarly any specified $s$ distinct sites, for fixed $s$, have joint hit probability $`\Theta_s(k^{-s})`$. Use $`\Theta_s(k^s)`$ choices of compatible distinct steps, probability $`(2/d)^s`$ to hit the targets, and a constant lower bound to complete the list.
3. A diagonal changes with its hit. An off-diagonal changes with probability one half conditional on at least one of its ends hit, by the independent uniform latent bits. Consequently each input changes with probability at most $`\rho`$. If any input uses a site outside class zero the loss compared to $`\rho`$ is $`\Omega(1/k)`$. If two distinct entries share a site they change jointly with probability $`\Omega(1/k)`$, by hitting exactly that site among the involved ones and setting the other involved bits to one. Therefore fewer than $q$ entries, a nonzero-class site or overlap already loses $`\Omega_q(1/k)`$ by the union bound with one intersection subtracted, compared with $q$ disjoint class-zero diagonals in parity. The latter achieve $`q\rho-O_q(k^{-2})`$.
4. With disjoint entries, any Boolean table other than parity or its complement misses an edge of the input cube. Force the corresponding input to change by a single hit and fix the other entries at that edge. Independent disjoint latent bits give this event probability $`\Omega_q(1/k)`$. It suffices to consider parity.
5. For parity on disjoint entries replace one off-diagonal by a uniformly chosen end as a diagonal. Conditional on the hits and the other entries, nothing changes in mean when at most one end is hit. On hitting both ends, the old contribution is a fair change bit and the new one always changes. The gain is $`1/2`$ unless the remaining parity changes, when it is $`-1/2`$. The probability of hitting both is $`\Theta(1/k^2)`$, while hitting both and any other involved site costs $`O_q(k^{-3})`$. Some replacement thus strictly improves the average. These strict losses dominate the empirical tolerance. In the absence of off-diagonals the claim follows.

This proves also the estimate for $`D_q`$. The proof keeps physical changes of a cell distinct from the event that its incident sites are touched.

Now count the common inputs to the reader's table. A position outside the array cells and their copies is common. Treat a copy or complement as the corresponding input to the table. For $`h\ge2`$ take $`q=h-1`$.

* With no common inputs, apply (6).
* With at least two common inputs, let $S$ be the remaining packet of at most $`q-1`$ entries. Average the original linear form after adding all linear masks on $S$. On any key with no changes on $S$, this retains the success bit of the original corrected cut. On every other key the average is $`1/2`$. The improvement of the corrected cut over this average is at most half the probability that $S$ changes anywhere. Hence fresh success is at most $`A_*+(q-1)\rho/2+O_h(\sigma)`$. This is smaller than the claimed upper bound for large $k$.
* With one common input, fixing its two values gives two tag-only tables plus the same parity. At any key let their success bits be $`a_0,a_1`$. The chosen response is at most

```math
                  \frac{a_0+a_1+(a_0\mathbin{\mathrm{xor}}a_1)}2.
```

The last term inside the numerator is disagreement of a single table on at most $q$ entries, since the common parity cancels. The estimate for $`D_q`$ gives the desired upper bound. These cases allow even arbitrary values of the common inputs at the keys, provided the two words agree on them. In particular the argument is valid for matched substitutions without guessing those common inputs.

For the converse choose a maximizing set of diagonal cells for $`D_q`$. Use the planted parity and add their parity multiplied by the one common bit indicating $`\phi=+1`$. The common bit says exactly when the first response fails, so the last displayed upper bound is attained key by key. Both constituent parities have mean success $`A_*+O_h(\sigma)`$ by the small-mask estimate. This proves (1). The successful fresh corrections can be found to the stated accuracy with the public trials above, extending the product test to all sets of up to $`h-1`$ diagonal positions. For the two individual promise thresholds use $`2^a\ge k/64`$ and $`r/d\ge1/k`$.

**Quantifiers.** The construction concerns exceptional high matrices. The [usual upper bound](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) and the [fresh diagonal optimization](a-polynomial-choice-at-the-best-fresh-address-score.md) average or take high probability under a different draw of those rows. They are consistent with (1). The efficient supply here uses a known relation among rows, while the public tests require only a property of physical responses. The separation between the two objectives on that supply is unconditional. The existence of a reader that can exploit which old word is real at the higher threshold is open.

## Checks

[The reduced signed comparison](../experiments/comparing_a_planted_parity_to_the_common_diagonal_guarantee.py) and [the Lean identities](../lean/SeparatingTheBalancedAndThePlantedCharacter.lean) are at `4aa508a38`. The experiment keeps 4,614,867 signed clauses in one numbering and changes only the signs in old padded unit clauses. Both endpoints satisfy the actual clauses in all eight trials. An early check on the test itself incorrectly required changes at occurrences outside those units. It now checks the changed clauses and verifies the whole print after each edit.

The public diagonal computation gets only the clauses and arity. Among 256 masks the best fresh fraction is $`7/8`$. A five-row odd dependency caps the simultaneous guarantee at $`4/5`$, attained by the five separate misses. The recovered weight test at the reduced power has squared error $`4358752/6890625`$. There are two bypasses to this particular cap. The generator's pair of distinguished diagonal bits is separated at six roots. A gate actually present at position 256 before signing is its failure indicator up to complementation. Gating a uniformly selected diagonal with that flag raises the average to $`7/8`$, and always selecting site zero succeeds on all eight. Unrestricted array parities realize all 256 patterns on the eight particular pairs. These bypass checks use the generating data. The example has types with multiplicities two, one and one, and a short table. It cannot establish the estimates for the optimal corrected law in (1).

A separate exact check at two hits per type includes all 4,096 lists. Retaining distinctness leaves 224 lists of positive planted sign and 96 negative, so conditioning as if the two retained counts agreed would change this small example. The calculation tests the two signed terms before and after retention on all 256 masks. Binary trace magnitudes are checked directly at field degrees four, six, eight and twelve for every allowed divisor of the half degree. Lean 4.19 at trust zero checks the class inequalities, three-factor bound, adding the two relative estimates, selecting between two responses and the one-pair replacement arithmetic. The probability, physical representation and complexity arguments above are mathematical arguments outside that formal coverage.
