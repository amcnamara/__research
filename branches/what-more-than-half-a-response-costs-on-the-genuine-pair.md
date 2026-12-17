# What more than half a response costs on the genuine pair

December 17, 2026. BIAS, family 947, r1882.

**There is a public test on the output tape that makes any fixed positive genuine excess at the known scale sufficient.** It asks whether the linear part gets more than half of a particular response to changing the root weights. Public cuts can separately pass this test almost optimally, or give the established genuine guarantee. Obtaining the guarantee on the passing tapes remains open.

For each fixed target excess we can test to within an inverse polynomial above half the ideal response. An unrestricted verified search for the two words would pass on ordinary draws with a constant genuine gain.

The half is sharp for the comparison with fresh addresses. A single array parity can simultaneously take half the optimal ordinary fresh excess and half the new response, to first order. This statement is per cut, with no mixing between separately priced algorithms. It does not give a genuine guarantee on any input.

## Definitions and test

Use the [ordinary signed draws and public erasure](pricing-a-corrected-cut-while-keeping-specified-signs.md#which-scores-are-priced) at $`c=1`$. Keep the layout independent of the late coefficients. Set $`m=2^k`$, $`\sigma=\sqrt k/m`$, $`r=2k`$, $`d=ML`$, $`512k\le M\lt1024k`$, $`L=\Theta(k)`$. On the $`m^{26}`$ measured keys let $v$ be the toggle, $E$ the event of $r$ distinct sites. On this event the public table gives the group occupancies $`j_i`$ from the changed diagonal cells. Each group contains $L$ sites. They and the array are recognized as in the [earlier pricing calculation](pricing-a-corrected-cut-while-keeping-specified-signs.md#accuracy-needed-from-the-low-comparison). Order groups by their smallest physical diagonal position. This fixes them independently of the late coefficients on a successful acquisition. Keep just the two representatives per valid key. No satisfying assignment is supplied.

For a printed parity $R$, let $`u_R`$ be its separation **sign**, one when it agrees on the two words and minus one when it separates. It is computable at every valid key of the erased table, regardless of the old representative. Define

```math
            B(R)=\mathbb E {\bf1}_E u_R,\qquad
            Z(R)=\mathbb E {\bf1}_E T(j)u_R,                          \qquad (1)
```

where $T$ will be a signed function in $`[-1,1]`$. The expectations use the entire uniform key space. We want small $B$ and large $Z$. Use the linear part as printed, before any correction, to determine whether to keep a reader tape. Fix any $`0\lt\gamma\lt1/2`$. The test is

```math
                          Z(R)\gt(1/2+\gamma)\Gamma .                 \qquad (2)
```

For the reduced margin use (12) below. For implementation take rational constants and polynomial bit sizes. The positive rational $`\Gamma`$ is defined below. All tests and the specified cut constructions have polynomial caps. Treat failed acquisition as declining the test. The price parameters can be fixed as specified, including in (2). Uniform generation of the parameters is used only for a separate assertion about lists of cuts.

The following hold with probability tending to one on the fixed part. The little-oh estimates are uniform for fixed $`h,\gamma`$.

1. $`\max_R Z(R)=(1+o(1))\Gamma`$ and there is a polynomial construction achieving this. Even with an arbitrary Boolean table on at most $h$ positions added, the response defined by (1) for the corrected sign is at most $`(1+o(1))\Gamma`$. For the latter comparison use the same early representatives or the standard [matched substitutions](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at each key.
2. Every passing parity has $`|B(R)|=o(\sigma)`$. **Every** one of its corrections on at most $h$ positions has absolute fresh signed mean $`o(\sigma)`$. This includes choices of sites after looking at the whole input. Thus a uniform reader securing a signed genuine excess $`a\sigma`$ for any fixed $`a\gt0`$ **after setting its failing tapes to zero** would imply $`\mathrm{NP}=\mathrm{RP}`$. The precise averaging requirement is given below.
3. Write $`\Lambda=\max_R(-B(R))=\Theta(\sigma)`$. There is a public single parity with $`-B=(1/2+o(1))\Lambda`$ and $`Z=(1/2+o(1))\Gamma`$.

In particular $Z$ is a filter on the very cut being tested. Large response alone does not establish a positive genuine score. The [earlier relative estimate](charging-a-correction-against-the-same-printed-parity.md) still compares corrected and linear scores on the same draw.

## A small change of the root weights

Take $`s=\lfloor k/\sqrt{\lceil\log_2 k\rceil}\rfloor`$. Pair up the first $`2s`$ groups in order. Let $A$ be a mask containing all sites in half of the remaining groups and no other sites. In each pair choose a number $`t_i\in[1/4,3/4]`$, for instance $`1/2`$ for every pair. Define the coefficients

```math
       c_0(t)=1-t^2/2,\quad c_2(t)=t,\quad c_4(t)=-1/2,\qquad
       g_t(a)=
         \frac{c_a(t)L^4}{\binom 4a(L)_a(L)_{4-a}}
           \quad (a=0,2,4).                                         \qquad (3)
```

Here $`(L)_a`$ is a falling factorial. On a pair with occupancies $`(a,4-a)`$ at one of these three values, use $`g_{t_i}(a)`$, and zero on any other pair of counts. For large sizes all factors have magnitude at most one, since $`c_0\le31/32`$. Multiply them over the pairs and multiply also by $`\chi_A(v)=(-1)^{A\cdot v}`$ to obtain $`T(j)`$. Let $`d'=(M-2s)L`$, $`r'=r-4s`$, and define

```math
    \Gamma =
      \frac{(r)_{4s}}{(4!)^s M^{4s}}
      \left(1-\frac{2s}{M}\right)^{r'}
      \frac{(d')_{r'}}{(d')^{r'}} .                                 \qquad (4)
```

For large $k$, $`\Gamma\ge 2^{-46s}`$. Indeed each selected step contributes at least $`k/M\ge2^{-10}`$ before dividing by the factorials, $`4!\lt2^5`$, avoiding the $`2s`$ groups costs at most a factor $`\exp(4sr/M)`$, and the distinctness factor on the other sites is bounded below by a constant.

One interpretation is the opponent changing the uniform weights to

```math
                         1-\eta T(j),\qquad \eta=2^{-k+64s}.            \qquad (5)
```

These differ from one by at most $`m^{-1+o(1)}`$, and $`\eta\Gamma/\sigma\to\infty`$. Their normalization on $V$ is common to all cuts. Thus for success the objective before a common scaling and offset is $`-B+\eta Z`$. The small change need not admit a positive expansion as in [the previous list result](pricing-a-corrected-cut-while-keeping-specified-signs.md#allowed-changes-of-distribution).

## Evaluation on the same draw

For a diagonal mask $P$ the ideal experiment uses independent uniform full labels and independent uniform initial latent bits. Put $`K_a(x)`$ equal to the expected sign of the product of $a$ distinct draws without replacement from a group of $L$ signs of mean $x$. Let $`x_i,y_i`$ be the two group means in pair $i$, using signs $`(-1)^{P_j}`$ of its sites. Then

```math
 \begin{aligned}
 F_t(x,y)&=(1-t^2/2)K_4(y)+t K_2(x)K_2(y)-K_4(x)/2,\\[0pt]
 Z_{\rm ideal}(P)
    &=\Gamma\,\lambda_{d',r'}(w)\prod_{i=1}^s F_{t_i}(x_i,y_i),
 \end{aligned}                                                     \qquad (6)
```

where $w$ counts the ones of $`P+A`$ on the unpaired sites, and $`\lambda_{d',r'}(w)`$ is the distinct-sample sign product mean on those sites. Indeed, choose which four ordered steps visit each pair, all other steps avoiding these groups. A given allocation $`(a,4-a)`$ has an additional factor $`\binom 4a (L)_a (L)_{4-a}/L^4`$ for its order and distinct sites. This cancels the denominator in (3). Remaining distinctness is in (4). No independence of hit indicators conditional on distinctness is presumed.

The estimates used to pass from (6) to the empirical comparison are as follows. For each fixed choice of the parameters independent of the draw, the [high comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences) still gives additive error $`O_h(\sigma)`$ simultaneously for the cuts, including with multiplier $T$. This multiplier depends only on the ordered high list. In particular the parities of occupancies outside the pairs are fixed by it. Multiply its factor $`G_z(I)`$ in that comparison by $`T(I)`$. Its bound, the singleton saving, the finite differences and all test counts are unchanged. The [low freeze](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) and its interpolation error apply unchanged since the multiplier is then fixed. As usual the estimates before a support union apply on each support's own freeze. Use the generating coordinates to state these events even if the public reconstruction fails. The actual printed computation on the good event agrees with those coordinates.

For pure parity the initial latent sign $f$ is quadratic in the exponent, and the ideal comparison is the convex average of (6) with weights $`\widehat f(P)^2`$. This follows by averaging $`f(x)f(x+v)`$ over uniform $x$. The support is an affine flat with uniform weights. One direct proof squares a Walsh coefficient and sums first over differences of inputs. The only surviving differences are in the polar radical, and there the quadratic difference is linear. The square is thus constant on the masks extending that linear restriction and zero elsewhere.

For the table comparison, fix its visible sites $U$ as in the low freeze, with $`|U|\le4h`$. An ordered pattern touching these sites can involve at most $`4h`$ of the designated pairs of groups. To be explicit, discard from the product estimate all pairs containing a site of $U$, even if that site was not hit. Keep (4)'s assignment of the step sets to the pairs and the remainder. On every undiscarded pair, averaging the ordered choices still gives the exact factor in (6) for any fixed exterior Fourier mask. Indeed the correction can depend on the ordered hits at visible sites, but it does not inspect the other group choices in this conditional expectation. On each discarded pair use the absolute bound $`\sum_a |c_a|\le3`$. On the unpaired sites take the absolute bound one after paying for their distinctness. On an exposed pair, for each allocation the probability of touching $U$ after choosing distinct sites is at most $`4|U|/L`$. On the remaining outside sites the bound is $`r'|U|/d'`$. The change due to the table requires such a touch.

In the [section Fourier calculation](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity) each fixed pair of visible strings costs at most one in summed absolute products of coefficients by Cauchy–Schwarz. Their number is bounded in terms of $h$. As shown next, the product of any subset of the factors in (6) is at most $`1+o(1)`$ in absolute value. It follows that the difference in empirical $Z$ between the corrected and linear cut is at most

```math
                              O_h(\Gamma/k+\sigma).                   \qquad (7)
```

In particular the decision to use the linear part only in (2) costs a vanishing fraction of $`\Gamma`$. The density multiplier and all errors were applied to the full ordered hit law. Averaging $`|T|`$ first without cancellation on the untouched pairs would lose an exponential factor in $s$.

## Which masks can respond

The error in replacing $`K_j(x)`$ by $`x^j`$ at $`j\le4`$ is $`O(1/L)`$ by the probability of a repeat. The resulting polynomial in (6) is

```math
                  y^4-\frac12(x^2-ty^2)^2 .
```

At $`0\le u,v\le1`$ and $`0\le t\le1`$,

```math
              |u^2-(v-tu)^2/2|\le 1-(v-t)^2/4.                      \qquad (8)
```

For the upper bound use $`(v-t)^2\le2(v-tu)^2+2(1-u)^2`$, and the expression is at least $`-1/2`$. Apply (8) at $`u=y^2,v=x^2`$. Thus each product in (6) has absolute value at most $`\exp(O(s/L))=1+o(1)`$. Realize the positive bound to first order by taking $`y_i=1`$ and choosing $`x_i`$ nearest $`\sqrt{t_i}`$ on the sign grid, and $`P=A`$ outside all pairs. The choice takes only rational comparisons and uniform tie-breaking conventions such as first in physical order. Its outside factor in (6) is one. This proves the first claim with (7). For this particular mask $`B=o(\sigma)`$ by the next argument.

Outside the pairs write distance to a constant for the smaller weight after complementing the entire unpaired set or leaving it alone. For any fixed $`\gamma\gt0`$, a mask whose ideal response in (6) exceeds $`\gamma\Gamma`$ must be within $`C_\gamma k`$ unpaired site changes of $A$ or its complement. To check this, write $`w\le d'/2`$ for the distance of $`P+A`$ to a constant. For a mean $`b=1-2w/d'`$, the distinct-sample signed expectation including the retention probability has absolute value at most

```math
    \max(1/64,b)^{r'}\prod_{i=0}^{r'-1}(1+64^2 i/d').
```

Use the signed-permutation expansion of distinctness, charging a cycle of length $`j\ge2`$ at most $`(d')^{1-j}`$ before division by the clipped means, as in [the distinct product estimate](when-a-large-fresh-address-advantage-still-leaves-the-genuine-gap.md#signed-products-with-distinct-sites). The product and inverse retention probability are bounded. Since $`r'=\Theta(k)`$, this gives the stated distance bound.

Now suppose (2) holds. In the affine Fourier support, more than half the masks have ideal response greater than $`(\gamma/2)\Gamma`$, by (6), the bound $`1+o(1)`$ and the empirical error. Take any direction of the support. Translating its good half by this direction meets that good half. Hence every direction is within $`2C_{\gamma/2} k`$ unpaired site changes of a constant. Adding these directions to a single good mask shows that **every** mask in the support is within $`3C_{\gamma/2} k`$ unpaired changes of $A$ or its complement. An inference from just one large coefficient of a general parity would not give this conclusion.

## Why the ordinary mean then vanishes at the first scale

We prove that for all diagonal masks in this last neighborhood, simultaneously,

```math
                                |B(P)|=o(\sigma).                     \qquad (9)
```

A union bound over all choices of $`O(k)`$ changed sites does not suffice. First the absolute ideal mean is $`o(\sigma)`$, by the same clipped estimate on the whole population. The outside orientation is balanced up to $`O_\gamma(k)`$ sites and the paired portion is $`2s/M=o(1)`$ of the population. Thus its absolute mean sign per draw tends to zero. We need the empirical error as well.

Write $`p_i\le1/2`$ for the minority fraction in group $i$ and $`W=\sum_i p_i`$. Uniformly at large $W$, use the [exponential saving retained by the minority net](a-polynomial-choice-at-the-best-fresh-address-score.md#only-a-bounded-total-minority-can-optimize). For any fixed requested tolerance $`b\sigma`$ this bounds the centered error by that tolerance for $`W\gt C_b`$, for a fixed sufficiently large $`C_b`$. This is the centered estimate, valid in absolute value. Take $`W\le C_b`$ in the remainder.

After the low comparison, the function of a high list has the form

```math
     F(j)=P_E(j) \prod_i \epsilon_i^{j_i} K_{j_i}(1-2p_i),
       \qquad P_E(j)=\prod_i (L)_{j_i}/L^{j_i},
```

with $`\epsilon_i`$ the majority sign. Use zero for $`P_E`$ and continue $`K_j`$ constantly past $`j=L`$ when needed. Choose a small fixed $`\delta\gt0`$. Factor $`F=H D`$, where $D$ is just the product of the $K$ terms with $`p_i\le\delta`$. In $H$ the minority counts of at most $`C_b/\delta`$ groups remain to be specified. Outside the designated pairs all but $`O_\gamma(k/L)=O_\gamma(1)`$ majority signs are prescribed up to a simultaneous complement, since a disagreement with the prescribed orientation costs at least $`L/2`$ sites. Inside the pairs use all $`2^{2s}`$ orientations. Thus $H$ has only $`\exp(o(k))`$ possibilities.

On a fresh independent high list, changing a single count by one changes its factor in $D$ by at most $`2p_i`$. Couple successive prefixes of a random ordering of its sites. Replacing one step in the list costs at most the sum of the bounds on its two affected groups. By [Boucheron, Lugosi and Bousquet, Theorem 5, Efron–Stein](https://www.upf.edu/documents/298368705/0/mlss_conc.pdf/5adccbb9-df87-e6db-f227-65c569084326?t=1745857895203#page=6),

```math
       \mathrm{Var}(D)\le \frac{8r}{M}\sum_{i:p_i\le\delta}p_i^2
                          \le \frac{8r}{M}\delta C_b .                \qquad (10)
```

The independence hypothesis is used on the steps at one root. Independence between all roots is unnecessary. The reason to apply the inequality to $D$ alone is to leave the unrestricted sign product in $H$.

Split each function as $`(\mathbb E D)H+H(D-\mathbb E D)`$. For the first term use the [bounded moment comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale) on $H$ with even order asymptotic to $`\sqrt{ks}`$. This is eventually below the available independence, is $`o(k)`$, and dominates the logarithm of the number of choices, at most $`2s\log 2+O_{b,\delta,\gamma}(\log k)`$. Thus these centered errors are uniformly $`o(\sigma)`$ with probability tending to one. For the second term use order equal to the available high independence, of order $k$, with variance at most (10) because $`|H|\le1`$. The count of full profiles with $`W\le C_b`$ is at most

```math
                       2^M\binom{M+\lfloor C_bL\rfloor}{M}.
```

Its logarithm is $`O_b(k)`$ **independently** of $`\delta`$. The simultaneous bound is $`O_b(\sqrt{\delta}\,\sigma+k/m^2)`$. Take $`\delta`$ sufficiently small after fixing $b$. With the low error included this proves (9) in probability, by taking every fixed positive tolerance. This use of little-oh does not assert failure probability $`o(\sigma)`$.

Averaging (9) over the affine Walsh support proves the claimed ordinary estimate for passing linear parts. The [relative correction bound](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines) is $`O_h((|B|+\sigma)/k)`$. Apply it once to get the same conclusion with the reader's table left in place. For the matched comparison, make the standard reservation separately for each output support, moving all required dependent prefixes and keeping all other early taps. For the erased table, choose representatives from the early measurements alone. Both applications have fixed early data at each point before drawing the late coefficients.

## The genuine test and its remaining assumption

Here is one sufficient condition with no extrapolation across the exceptional events in (9). Suppose a uniform polynomial-time reader on the signed layout has, for some fixed $`a\gt0`$ and every large promised input,

```math
  \mathbb E_{\rm tape}
     {\bf1}_{\rm pass}
      (2{\bf1}_{\rm separates\ actual\ pair}-1)\ \ge\ a\sigma.        \qquad (11)
```

Equivalently, if $p$ is the fraction of all tapes passing on that print and $q$ is their conditional separation probability, the left side is $`p(2q-1)`$, zero when $`p=0`$. In particular $`p\ge a\sigma`$ is necessary and is insufficient by itself. The denominator here counts **all** reader tapes at the genuine pair. In contrast (1) counts the full key space with zero on failures of distinctness.

Use the price parameters $`t_i=1/2`$, or any fixed public independent choices. There is no additional promise of honest success on rejected tapes. Make the public test on the linear part of the actual output with the fixed part of the same print. All acquisition and scoring clocks are polynomial, including off promise. A filter can use a fair parity on declined tapes.

Take a typical fixed part of the generator. The rank, lifting and mask hypotheses of [the old-clause conversion](when-renaming-only-the-old-clauses-recovers-the-word.md#availability) hold. Use the public variants there for every observed output of the reader. Each of its variants keeps the **same parity** and uses a legal table on at most $h$ invariant names. The test (2) makes no reference to the variant. By (9) and the correction estimate, on a good fixed part **every** passing variant has ordinary valid-key excess in the units of (11) at most $`a\sigma/2`$, since the valid fraction is bounded below. This assertion is independent of how the reader depends on the old clauses.

For clarity, run the [permutation comparison](when-renaming-only-the-old-clauses-recovers-the-word.md#the-packet-test) directly with uniform valid-key weights. Score zero off $V$ or on a failed filter, and use twice separation minus one otherwise. On a random permutation and complementation of the old word by reprinting only its clauses, the genuine term has expectation at least $`a\sigma |V|/m^{26}`$ by (11). For the **same** observed cut keep its variant index at the genuine early readings and average the key independently. Its term has expectation at most $`a\sigma |V|/(2m^{26})`$. The difference has exactly the nonzero key frequencies of the cited comparison, as only the constant key frequency has been removed. Its inverse-polynomial size suffices for the weight-slice decoding and verification there. The filter depends on the printed cut and the unchanged erased table, so evaluating it in the decoder uses no unknown variant index. Invalid calls, unpromised old trials and other fixed parts are never presumed to give a witness. Check all candidates. The distribution of good fixed parts has probability tending to one for each unique source. Isolation and verification give $`\mathrm{NP}=\mathrm{RP}`$ under (11).

Alternatively one can use (11) with the positive lower bound averaged over the entire ordinary generator for every old unique source, with zero off distinctness, paying for all other failures before taking that average. Here the unconditioned upper bound on the favorable side of the matched fresh mean is $`o(\sigma)`$. Indeed the standard simultaneous $`O_h(\sigma)`$ upper bound for **all** cuts on that side has failure $`O_h(m^{-4})`$ by the [original comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). The events of probability $`o(1)`$ on which (9) can fail can be charged that coarser bound, and the $`O_h(m^{-4})`$ exceptions can be charged one. The public acquisition checks on the ordinary draw used by (2) need only succeed with probability tending to one in this argument. This gives the [signed difference hypothesis](recovering-the-old-word-from-shifted-address-pairs.md) using the zero score on rejected tapes.

The stated excess is required **on the gated output**. High average price and high average genuine success separately would not imply (11). Direct search for the words, if available, is not ruled out by any price calculation.


Conversely, under $`\mathrm{NP}=\mathrm{RP}`$ the generator version is attainable with even a constant expected excess. Use verified SAT search and a blocking condition to recover the two true words on promised prints, amplifying to failure probability at most $`m^{-4}`$. Compute the diagonal peak choice in (6). If it fails to separate the two recovered words, add any one differing diagonal site. Such a site exists on $E$. On typical prints the changed mask passes too, simultaneously for every one-site modification. Indeed this changes one group factor by $`O(1/L)`$ by coupling at most four draws in that group, or changes the outside factor from one to $`1-2r'/d'`$. The empirical error is uniform. Thus except on an event of probability tending to zero we get separation and pass whenever $E$ holds. All exceptions cost at most one in absolute value and $`\Pr(E)`$ is bounded below. Passage on every exceptional layout remains unproved. It explains why restricting to the passing cuts cannot itself rule out direct search.

## Approaching half to inverse polynomial accuracy

There is also a version with a much smaller premium above half. For each fixed $`a\gt0`$ in (11), some sufficiently large **fixed integer** $`b\gt1`$ works in the following replacement for (2).

```math
 \begin{aligned}
 D_i&=\max_{x,y\ \mathrm{on\ the\ sign\ grid}} F_{t_i}(x,y),\qquad
 Z_*=\Gamma\prod_i D_i,\\[0pt]
                Z(R)&\gt Z_*/2+2^{-\lfloor k/b\rfloor}.
 \end{aligned}                                                      \qquad (12)
```

Use the $`L+1`$ possible signed means in each coordinate. All maxima are computable by enumeration. For large sizes the absolute maximum of each factor is its positive maximum by (8)'s proof and the peak example. Thus $`Z_*`$ is the exact ideal optimum, including over linear parities of the whole array. It differs from the best empirical **linear** response by $`O(\sigma)`$ on the simultaneous comparison event. We test the linear part even when a correction is being used, since (7) could cost more than this new premium.

Here are the parameter choices. For every fixed $`\epsilon\gt0`$, some $`\rho\gt0`$ ensures $`|B(P)|\le\epsilon\sigma`$ simultaneously for all masks at unpaired distance at most $`\rho d'`$ from $A$ or its complement, with probability tending to one. Repeat the proof of (9). The ideal clipping still applies for $`\rho\lt1/256`$. In the proof at bounded minority, choose the cutoff and diffuse tolerance so the two errors from large minority and from the second term following (10) each cost at most $`\epsilon\sigma/4`$. The logarithm of the first term's count now increases by at most $`O(\rho\log(1/\rho)k)`$, since at most $`2\rho M`$ outside orientations change. Use even moment order asymptotic to $`\alpha k`$, first taking $`\alpha\gt0`$ sufficiently small in terms of $`\epsilon`$ and below the independence fraction. The single bounded-variable moment norm of the centered average is $`O(\sqrt\alpha\,\sigma+\alpha k/m^2)`$. At threshold $`\epsilon\sigma/4`$ its tail is therefore at most $`2^{-\alpha k/2}`$ for large sizes by Markov. Then choose $`\rho`$ small enough that the entire first count costs less than $`2^{\alpha k/4}`$.

The relative correction bound adds $`o(\sigma)`$ under this restriction. Choose $`\epsilon`$ sufficiently small in terms of $a$ and the lower bound on the valid fraction, keeping the bound $`a\sigma/2`$ in the comparison following (11). Outside unpaired radius $`\rho d'/3`$ the ideal response has absolute value at most $`e^{-c_\rho k}`$ for some $`c_\rho\gt0`$, by the clipped estimate in (6)'s application. Choose $b$ so this and the linear empirical error are both little-oh of the premium in (12). If at most half the support lay inside that smaller neighborhood, the average would be at most $`Z_*/2+e^{-c_\rho k}`$ before the empirical error. Thus (12) forces strictly more than half inside. The same translation argument puts the whole support inside radius $`\rho d'`$. Both versions of the genuine comparison go through with this premium. The choice of $b$ may depend on the required genuine constant. There is no claim of uniform little-oh in (9) on this enlarged neighborhood.

## Attaining half of both on one parity

Use the [ordinary choice](a-polynomial-choice-at-the-best-fresh-address-score.md#actual-selection) to take a diagonal mask $P$ with $`-B(P)=\Lambda+o(\sigma)`$ and $`W(P)=O(1)`$. Let $Q$ be the exact diagonal choice attaining $`Z_*`$ in (12), setting the outside mask to $A$. Take $e$ to be the all-ones vector on the sites. The following four votes have the indicated values to first order.

| Vote | $`-B/\Lambda`$ | $`Z/\Gamma`$ |
| --- | ---: | ---: |
| $P$ | 1 | 0 |
| $`P+e`$ | 1 | 0 |
| $Q$ | 0 | 1 |
| $`Q+e`$ | 0 | 1 |

On every retained key the extra sign from $e$ is one because $r$ is even. The first column follows from (9) and the ordinary choice. For the second column, at all but a bounded number of the designated pairs for $P$ both minority fractions are at most $`1/100`$. There $`x^2\ge(49/50)^2`$, so (8) saves a fixed factor for every admissible $t$. The empirical error is negligible compared with $`\Gamma`$. For $`Q,Q+e`$ the ideal value is exactly $`Z_*`$.

The two vectors $`e,P+Q`$ are independent, as follows also from their different response columns at large sizes. On latent input $x$ choose the exponent

```math
                       P\cdot x+(e\cdot x)((P+Q)\cdot x).
```

This is one parity on the upper triangle, using the public array incidences. The fixed sign offsets cancel in the comparison. The two parenthesized linear bits are jointly uniform on a fresh latent input. At a fixed toggle the mean separation sign is exactly the average of the four votes, by summing over these two bits. Equivalently its squared Walsh coefficients are $`1/4`$ on this four-element set. Returning to the actual draw costs $`o(\sigma)`$ simultaneously for ordinary and weighted signed means by the [low comparison](pricing-a-corrected-cut-while-keeping-specified-signs.md#accuracy-needed-from-the-low-comparison), with $T$ already fixed at the high lists. This proves assertion 3. Moreover $`|Z-Z_*/2|\le e^{-c k}`$ for some fixed $`c\gt0`$ at large sizes. Indeed with $`\epsilon`$ less than half the ordinary lower constant for $`\Lambda/\sigma`$, the comparison after (12) puts $P$ **outside** the corresponding neighborhood. Its ideal response is exponentially small by clipping, and the empirical errors for all the linear responses are $`O(\sigma)`$. This identifies the boundary for a **single output**. A reader allowed to mix outputs and to report their average response has different options.

## Why a fixed polynomial list can lose almost the whole change

The small perturbations in (5) also separate two algorithmic questions. On a typical print, for any fixed polynomial size bound, let a list of corrected cuts be chosen using even the entire print. Choose the parameters only afterwards. Then some permitted parameters give the list at most $`o(\eta\Gamma)`$ in the objective $`-B+\eta Z`$, while one publicly constructible diagonal mask gets $`(1-o(1))\eta\Gamma`$. Here the little-oh on the list is an upper bound. We allow mixtures of its cuts and the usual invariant correction tables of the signed comparison. The same upper bound holds for the matched scores. Thus a single precomputed list cannot extend the earlier additive approximation to all these weights.

To prove this, draw the $`t_i`$ independently, each on an equally spaced grid of $`2^{\lfloor\log_2 k\rfloor}`$ values in $`[1/4,3/4]`$. For a fixed diagonal mask and one block, take $`p=\lfloor\sqrt s\rfloor`$. By (8),

```math
      |F_t(x,y)|\le
            \exp\big(C/L-(x^2-t)^2/4\big),\qquad
      \mathbb E_t |F_t(x,y)|^p\le
            e^{Cp/L}\big(O(p^{-1/4})+e^{-\sqrt p/4}\big).
```

Split the grid at distance $`p^{-1/4}`$ from $`x^2`$. This estimate is uniform in the mask. Tensor the estimate over the blocks and use convexity for the squared Walsh weights of any fixed array parity. The probability that its absolute ideal response exceeds $`\Gamma e^{-\sqrt s}`$ is bounded by

```math
       e^{p\sqrt s+O(ps/L)}\big(O(p^{-1/4})+e^{-\sqrt p/4}\big)^s
                =\exp(-\Omega(s\log s)).
```

Since $`s\log s\gg k`$ with ratio tending to infinity, this beats the list size. This part works after fixing the entire draw, using each listed parity as a fixed mask in the ideal formula.

For the empirical comparison use a different order of averaging. For any fixed parameter vector the simultaneous estimates leading to (6) and (7) hold with probability tending to one uniformly in that vector. Hence on a set of draws of probability tending to one, at least half of the grid choices satisfy these estimates, by Markov on the bad fraction. No union bound over the grid is required. On each such draw, for **every** list, some grid choice has both properties. The comparison error $`O_h(\Gamma/k+\sigma)`$ gives $`o(\Gamma)`$ even with the corrections. The ordinary upper bound $`-B\le O_h(\sigma)`$ for all cuts is $`o(\eta\Gamma)`$. The adaptive peak mask above has the required two scores by (6) and (9). The common scaling to success has denominator bounded above and below by positive constants, so the loss also holds at that scale.

This is a restriction on the use of a fixed list. The parameter-dependent choice reaching the peak is efficient, and a verified SAT search could ignore the entire comparison.

## Checks and limits

The [finite check](../experiments/testing_half_the_response_to_a_change_of_address_weights.py) sums over all distinct subsets in one pair at $`t=3/5`$, including the order factor. All 174 comparisons with (6) at $`4\le L\le7`$ agreed. For $`L=256,512,1024`$ it tested 17 distinct interior choices of $t$ per size. At the selected grid points the largest absolute errors from one were below $`0.00199,0.00099,0.00050`$ respectively.

On a reduced print of 4,614,867 clauses the same signed layout covers eight true pairs by changing only old unit polarities. Use one pair of groups of size four with four visits. This small size needs rescaling of (3). We give integer totals $`(-\sum u,\sum 27g_{1/2} u)`$, where the second weights at counts $`0,2,4`$ are $`252,4,-144`$, and zero otherwise. For a bounded weight divide the latter by 252. With left group given by the binary mask of decimal value 90, maxima over the 256 diagonal masks are 6 and 8 separately. The four masks $`6,22,74,90`$ give $`(6,0),(0,8),(2,0),(4,8)`$. Four choices translating the selector inputs produced totals $`(2,0),(6,0),(4,8),(0,8)`$ on the actual words. Their average is $`(3,4)`$. The agreement with the four votes was checked at each key. In particular $`(4,8)`$ exceeds half in **both** coordinates on this reduced example. The large-size conclusion cannot be applied here. Changing the left group to 45 gives second maximum 156 and at most 132 at ordinary maximum.

[Lean](../lean/TestingMoreThanHalfOfThePerturbedScore.lean) checks (8), the pair in a permuted support at more than half the response after scaling the upper bound to one, and the four translated evaluations of the selector. All three declarations pass Lean 4.19 at trust zero with standard axioms. The asymptotic estimates and search transfer are handwritten. No proof of (11) or unrestricted lower bound has been found.
