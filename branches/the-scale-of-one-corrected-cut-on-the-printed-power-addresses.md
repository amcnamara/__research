# The scale of one corrected cut on the printed power addresses

December 16, 2026. BIAS, family 947, r1871.

The [first price comparison](the-price-of-improving-a-prescribed-public-advantage.md) left a polynomial in the logarithm between its attainable and sufficient advantages. We reduce that factor to a constant on the same generator with a further **publicly tested** promise.

Fix any rational $`c\gt0`$ and fixed integer $`h\ge0`$. Use the [printed two-word class](a-prescribed-public-advantage-without-a-known-word-or-address.md), retaining the members passing the [public grouping and weight checks](one-public-parity-law-with-equal-gain-at-every-legal-address.md). The algorithm receives the proper ternaries in arbitrary signed order and the arity $n$. As before $`m=2^k`$ is the source size and $`n=m\,\mathrm{poly}(k)`$. Every gate, alias and sign has the same status as any other named position.

* A bounded polynomial-time algorithm already chooses a parity with separation probability at least $`1/2+a_c\sqrt{k}\,m^{-c}`$ on every sufficiently large member, for some $`a_c\gt0`$. It can ignore the correction.
* There exists $`B_{c,h}\lt\infty`$ such that **if** a uniform polynomial-time algorithm chooses a parity plus a Boolean correction on at most $h$ positions with separation probability at least
```math
                    \frac12+B_{c,h}\sqrt{k}\,m^{-c}                     \qquad (1)
```
on the actual two satisfying words of every sufficiently large member, **then** $`\mathrm{NP}=\mathrm{RP}`$. The same holds for a bounded evaluator with the [fixed-support promise](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice), via the previous conversion. In particular any factor tending to infinity over the first guarantee suffices.

There is no unconditional computational lower bound here. With verified randomized polynomial-time SAT search one can recover both words and achieve success arbitrarily close to one. We do not know how to establish (1). The comparison still holds if the promise is strengthened to require that all usable guard-one changes affinely span the even subspace, as defined in the [span check](one-public-parity-law-with-equal-gain-at-every-legal-address.md#a-span-check-on-the-generated-prints). This latter strengthening need not be certified by the reader.

## The estimate to replace

Keep the same sampling including dormant calls, all measurement rows, the public high matrix and its shared implementation. Use
```math
       N=2^b,\quad b=\lfloor 2ck\rfloor,\quad r=2k,\quad d=ML,\quad
       Ck\le M\lt 2Ck,\quad C=2^{3\lceil c\rceil+6}.
```
Both the number $M$ of groups and their size $L$ have order $k$ with constants depending on $c$. The $r$ group labels at field point $z$ form the ordered list $`H(z)`$. They are iid uniform in that list. As $z$ varies, lists are independent through the even order $`k/(16(1+c))\le T\le k`$ given in the construction.

Grant the [low-label comparison](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). Here $U$ denotes the visible sites, at most $`q=4h`$, as in that comparison. All late randomness inspected by the hypothesized support has been frozen so the high matrix is still independent. For each visible initial string, visible change, table and support we need the high average of [coefficient (5)](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity) for every outside character mask $P$. Write this coefficient as $`F_{z,P}(I)`$ for an ordered list $I$. We prove the bound
```math
 \left|\frac1N\sum_z
      \left(F_{z,P}(H(z))-\mathbb E_I F_{z,P}(I)\right)\right|
          \le A_{c,h}\sqrt{k/N}                                      \qquad (2)
```
simultaneously for those choices, except with probability $`O_{c,h}(m^{-c-3})`$. The expectation uses a fresh iid uniform list. None of the constants depends on the old word, the support-dependent freeze or the reader. Even the actual parity on all array positions can be chosen after inspecting the entire printed formula.

The previous calculation uses at most $`(L+1)^M`$ different count profiles for $P$. An event price exponential in $k$ would not suffice for a union over those profiles. Instead we approximate each profile by an exact finite expansion around one of $`\exp(O_c(k))`$ vectors. The coefficients of this expansion can have large total absolute value. We control this cost by a variance bound depending on where the expansion starts.

## Factorization and finite differences

Leave untouched every group meeting $U$. There are at most $q$ of them. Record the outside character counts in them exactly at cost $`(L+1)^q`$. Call the remaining groups ordinary. For each such group record whether a majority of its sites belong to $P$ and let $`w_i\le L/2`$ be the minority count. Resolve ties arbitrarily. Complementing the local character contributes the sign $`(-1)^{j_i}`$ when the group has occupancy $`j_i`$ in $I$ and all positions are distinct.

Use the ordered signed sum
```math
 K_j^{a,L}(x)=L^{-j}\sum_{v_1,\ldots,v_j\ {\rm distinct\ in}\ [a]}
                      \prod_{\ell=1}^j s(v_\ell),
 \qquad
 s(v)=\begin{cases}-1 & v\le x,\\ +1 & v\gt x.\end{cases}
```
It is zero for $`j\gt a`$ and one for $`j=0`$. In particular $`|K_j^{a,L}(x)|\le1`$ for $`0\le x\le a\le L`$. The distinctness probability stays inside this definition.

For fixed untouched counts and complement choices,
```math
                   F_{z,P}(I)=G_z(I)\prod_{i\ {\rm ordinary}} K_{j_i}^{L,L}(w_i),
               \qquad |G_z(I)|\le1 .                                 \qquad (3)
```
Indeed at each suffix the fresh lows are independent across the steps of $I$. Distinctness is checked separately in each group. In an ordinary group there is no possible visible hit, so the conditional correction mean cannot see any of these low labels. The entire ordered visible pattern, the low choices in the untouched groups, the complementary signs, and the suffix averaging can all be left in $`G_z`$. This function may be arbitrary subject to the stated bound and independence from the draw of $H$. It is common to every minority profile once the indicated choices have been fixed.

Write $`w=x+t`$ with $`x,t\ge0`$. Then
```math
 K_j^{L,L}(x+t)
       =\sum_{p=0}^{\min(j,t)} \binom jp
                (-2)^p\,\frac{(t)_p}{L^p}\,K_{j-p}^{L-p,L}(x).           \qquad (4)
```
This is the iterated [Krawtchouk forward difference, DLMF 18.22.21](https://dlmf.nist.gov/18.22.E21) in the distinctness normalization. Directly, expand each sign as its old value minus twice the indicator of a newly negative site. The $p$ marked visits must choose distinct sites among the $t$ new negatives, leaving $x$ old negatives on $`L-p`$ available sites. This proves (4) even beyond occupancy $L$.

## A net which keeps the minority counts

Let $`B=\sum_i w_i/L`$ on the ordinary groups. For $`B\lt1`$ take exact counts. There are at most $`\binom{M+L}{M}`$ possibilities. Otherwise use the bin $`B_0\le B\lt2B_0`$ starting at a dyadic power $`B_0\ge1`$. Choose a fixed small $`0\lt\theta\lt1/4`$, to be specified. Use integer step
```math
            a=\max\left(1,\left\lfloor\theta B_0 L/M\right\rfloor\right).
```
Round each count down to a multiple $`x_i`$ of $a$, leaving remainder $`t_i`$. Since $`a\ge\theta B_0 L/(2M)`$, the vector of multiples has $`\sum_i x_i/a\le4M/\theta`$. Thus there are at most $`\binom{M+\lceil4M/\theta\rceil}{M}`$ rounded vectors. For $`a=1`$ there is no rounding. For $`a\gt1`$ we have
```math
       a/L\le\theta B_0/M,\qquad \sum_i x_i/L\ge (1-\theta) B_0.       \qquad (5)
```

Expand (3) at the rounded counts by (4). For each nonnegative vector $p$ with $`u=\sum_i p_i\le r`$ the test and its scalar coefficient are
```math
 \begin{aligned}
 D_{z,p}(I) &= G_z(I)\prod_i \binom{j_i}{p_i} K_{j_i-p_i}^{L-p_i,L}(x_i),\\[0pt]
 \omega_p &=\prod_i(-2)^{p_i}(t_i)_{p_i} L^{-p_i}.
 \end{aligned}                                                       \qquad (6)
```
Here $u$ refers only to the expansion order. Use zero for terms with $`p_i\gt j_i`$ and omit directions with $`p_i\gt L-x_i`$. Crucially, the **test** is independent of every remainder. Its choices of $p$ cost at most $`\binom{M+r}{r}`$. The bin, rounded counts, orientations, untouched counts and all choices of support, visible bits and correction table therefore give a total of at most $`\exp(O_{c,h,\theta}(k))`$ tests. The support cost is polynomial in $`m\,\mathrm{poly}(k)`$ for fixed $h$. Each support has its own conditional sample space. As before one integrates a uniform bound over its freeze before taking the union across supports.

We have $`|D_{z,p}|\le\binom ru`$ since the product of binomial coefficients counts selections of marked steps with specified occupancies. Choose $`\epsilon\gt0`$ so small that for $`u\le\epsilon k`$ this envelope is at most $`m^{c/4}`$. For example use $`\epsilon\log_2(2\exp(1)/\epsilon)\lt c/4`$. When $`a\gt1`$ the absolute contribution of **all** larger orders at any $I$ is at most
```math
          \sum_{u\gt\epsilon k}\binom ru (2a/L)^u
                    \le 2^r(2\theta)^{\epsilon k}.
```
Indeed at each order the selections counted at the different $p$ are disjoint. Choose $`\theta`$ small enough to make this at most $`m^{-c-2}`$. Thus the tail costs at most twice that amount in the centered estimate. For exact counts only order zero enters.

## A saving from singly occupied groups

For the retained orders, on a rounded bin with $`a\gt1`$, we claim
```math
       \left(\mathbb E_I|D_{z,p}(I)|^2\right)^{1/2}
                \le A_0\exp(A_1 u-\kappa B_0)                         \qquad (7)
```
with constants depending only on $c$ and $`\kappa\gt0`$ uniform for $`\theta\le1/4`$. No assumption on the sign of $`G_z`$ is used.

The product of binomial factors is at most $`2^J`$ for $J$ the number of hits on the at most $u$ groups with positive $`p_i`$. Thus $`\mathbb E 16^J\le\exp(15ru/M)`$. Among ordinary groups with $`p_i=0`$ select at most $`M/2`$ with largest $`x_i/L`$, or all if fewer. Their total weight is at least
```math
                     ((1-\theta) B_0-u/2)/2
```
by (5), since no term exceeds one half. Whenever a selected group has exactly one hit, its remaining factor is $`1-2x_i/L`$. All uncharged residual factors have absolute value at most one. Let $Z$ be the product of just these singleton factors.

Set $`\lambda=r/M\in[1/C,2/C]`$. Take independent Poisson counts of mean $`\lambda`$ on all $M$ groups. Conditioning their sum to be $r$ gives the required occupancies by the multinomial formula. The conditional expectation of $`Z^4`$ is bounded by an absolute constant times the unconditional expectation. Indeed the counts on unselected groups have total mean at least $`r/2`$, so the mass of any value of this independent total is $`O(1/\sqrt r)`$. The conditioning event has mass $`\Omega(1/\sqrt r)`$. For the latter bound a Poisson variable of mean $r$ has a mode at $r$ and at least three quarters of its mass within two standard deviations. For the former, at large mean $v$ the first $`\lfloor\sqrt v\rfloor`$ probabilities above the mode $`\lfloor v\rfloor`$ are each at least $`(1+1/\sqrt v)^{-\sqrt v}`$ times the peak, by multiplying consecutive ratios. These facts give the asserted constant loss without any independence assumption **after** conditioning.

For the independent counts the expectation is
```math
       \prod_{i\ {\rm selected}}
        \left[1-\lambda e^{-\lambda}\left(1-(1-2x_i/L)^4\right)\right]
          \le\exp\left(-2\lambda e^{-\lambda}
                            \sum_{i\ {\rm selected}} x_i/L\right).
```
Apply Cauchy–Schwarz to $`\mathbb E[4^J Z^2]`$ and take the square root. The resulting fourth roots of the two moment bounds give (7).

## Summing the errors at the correct scale

We state the limited-independence step to make the two terms in the price explicit. [Skorski, APPROX/RANDOM 2022, Theorem 1 and Section 3.3, equation (29)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol245-approx-random2022/LIPIcs.APPROX-RANDOM.2022.15/LIPIcs.APPROX-RANDOM.2022.15.pdf#page=11) gives more detailed moment estimates for bounded sums. The elementary Bernstein version suffices **after** the net reduction.

For centered variables with $`|Z_i|\le b_0`$, independent through even order $T$, with total variance at most $`V_0`$, one has
```math
          \left\|\sum_i Z_i\right\|_T
               \le A_2\left(\sqrt{T V_0}+T b_0\right).                \qquad (8)
```
Indeed the even moment equals the corresponding moment for independent copies. For those copies, $`\mathbb E e^{t\sum_i Z_i}\le\exp(t^2 V_0)`$ when $`|t|b_0\le1`$, using $`e^x\le1+x+x^2`$ for $`|x|\le1`$. Average the two signs of $t$ and take the term of order $T$, with $`t=\min(1/b_0,\sqrt{T/V_0})`$. The zero-variance case is immediate.

Apply (8) to each fixed test in (6), summed at the $N$ points and centered. The envelope doubles on centering. The variance is bounded by the uncentered second moment. Since $`T\ge k/(16(1+c))`$, using a sufficiently large **constant** multiple of the moment bound allows the union over all the tests, with failure $`O_{c,h}(m^{-c-3})`$. Explicitly if the count is at most $`\exp(A_3 k)`$, use the multiple $`\exp(16(1+c)(A_3+(c+4)\ln 2))`$ in Markov's inequality at order $T$. Here $`\theta`$ is fixed before choosing the multiple. The test bound on each centered average outside this event, for $`a\gt1`$, is
```math
       O_{c,h,\theta}\left(
           \sqrt{k/N}\exp(A_1 u-\kappa B_0)+\frac{k}{N}m^{c/4}
                       \right).
```
For the exact counts there is just one term per profile with envelope one, yielding $`O_{c,h,\theta}(\sqrt{k/N})`$ directly.

For each rounded profile, use (5) and (6) to bound the cost, uniformly in the remainders. Take $`A_1\ge0`$, enlarging it if necessary. Then
```math
 \sum_p|\omega_p|e^{A_1 u}
   \le\left(1-2\theta e^{A_1} B_0/M\right)^{-M}
   \le\exp\left(4\theta e^{A_1} B_0\right).
```
We summed by independent geometric series, so this bound holds in particular over the retained orders. Take $`\theta`$ sufficiently small in terms of $c$ so that
```math
  4\theta e^{A_1}\le\min\left(\kappa,\ \frac{c\ln2}{8C},\ \frac12\right)
```
as well as satisfying the earlier tail requirement. Then the first term loses its exponential factor and the second contributes at most
```math
                 O_{c,h}\left(\frac{k}{N}m^{c/2}\right)
                   =o(\sqrt{k/N}),
```
since $`B_0\le M\lt2Ck`$ and $`N\ge m^{2c}/2`$. This proves (2), including all omitted-order costs. Choosing the profiles after the high matrix is revealed requires no further union.

## Transfer to the actual pair

In the [Fourier contraction](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity), sum the coefficient errors against products of two norm-one rows. Cauchy–Schwarz costs at most one per pair of visible strings. Thus the high step costs at most $`2^{2q}A_{c,h}\sqrt{k/N}`$, even for a parity chosen by arbitrary computation on the print. The same [signed energy bound](the-price-of-improving-a-prescribed-public-advantage.md#the-resulting-sign) applies after comparison to ideal labels, including for all table choices and all positions of copies and common gates. The ideal negative part is $`2^{-\Omega(k\log k)}`$, the low step costs $`O_h(k^6 2^{-l/2})`$ with $`l=\lceil 8(c+2)k\rceil`$, and all failure costs combined are $`O_{c,h}(m^{-c-3})`$. Therefore the [synthetic score](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) satisfies
```math
             \mathbb E S_{\rm syn}\ge -A_4\sqrt k\,m^{-c}
```
for a constant $`A_4=A_4(c,h)`$.

On actual addresses the chance of distinctness is $`p_*=(d)_r/d^r`$, bounded below by an absolute constant $`p_0\gt0`$ for all large $k$. Score zero without distinctness. On distinct draws the wrong endpoint, family, public check and span failures together cost $`O_c(m^{-c-3})`$ in unconditional probability by the [public tests](one-public-parity-law-with-equal-gain-at-every-legal-address.md). Thus (1) gives
```math
             \mathbb E S_{\rm act}\le -2p_* B_{c,h}\sqrt k\,m^{-c}
                         + O_c(m^{-c-3}).
```
No independence conditioned on passing a test has been presumed, and both scores are evaluated using the same public instance and algorithm. Choose $`2p_0 B_{c,h}\gt A_4+1`$. The gap exceeds $`m^{-c}`$ for sufficiently large $k$.

This is exactly the gap used in [the one-row search step](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). The number of substituted answers remains $`b+l`$. One guesses their other values and at most $h$ early readings, with the challenged row reserved away from them. The additional public tests impose **no** need to recognize whether an individual hybrid is on the promise. Run the reader on every query at the specified clock, score the reported cut at both candidate responses, and verify every decoded old proposal. The same polynomial-time unique search, isolation, padding and verification give $`\mathrm{NP}=\mathrm{RP}`$ conditionally on (1). This would also give the original signed BIAS operation on all forced histories. A conclusion $`\mathrm P=\mathrm{NP}`$ from this search consequence still needs, for example, the external hypothesis $`\mathrm P=\mathrm{BQP}`$. No such conclusion follows from merely attaining the smaller constant.

## Checks on the coefficient argument

[The finite difference control](../experiments/charging_the_count_grid_on_occupied_public_groups.py), `2ce1336ca`, passed on a clean signed archive.

* It tested 33,645 univariate sums including impossible occupancies, with 710 direct enumerations of ordered distinct low lists. Replacing the falling factorial in (4) by a power while keeping the displayed range failed 19,156 checks.
* With three groups, four sites each and four ordered hits, all 1,458 tests agreed with a direct low average for a kernel using the ordered visible hit and the high labels. Also exposing whether the last hit used low position zero changed 732 comparisons. This is an access control. The actual protected shares are needed in the argument leading to (3).
* At six groups of 64 and seven hits the 792 occupancy profiles included all 279,936 ordered high lists by multiplicity. All 16 directions with nonzero scalar weights satisfied the two deterministic envelopes for the tested coarse and fine counts, including the singleton factors. The [eighth-moment control](one-public-parity-law-with-equal-gain-at-every-legal-address.md#a-signed-circuit-where-the-correction-changes-the-answer) shows why an independence check is needed before applying (8).

```sh
python3 -B experiments/charging_the_count_grid_on_occupied_public_groups.py
```

[PublicCutProfile.simultaneous](../lean/OneOrbitBoundForAllPublicCuts.lean) covers the contraction from simultaneous scalar bounds. The expansion, variance estimates, actual-input concentration and search transfer here are mathematical arguments. The closest comparisons identified by the Krawtchouk forward-difference and limited-independence searches supply tools used in (4) and (8). Neither assumption supplies the public reader meeting (1). Priority remains open.
