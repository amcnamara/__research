# The information in a randomized record of the measured root

December 17, 2026. BIAS, family 947, r1875.

How much information about the old clauses must survive until the last coefficients become known? At the scale of the disputed constant the least cost for one more unit of **genuine** normalized separation is asymptotic to $k$ bits per unit if the whole record can be used, and $`2k`$ if the receiver gets a single bit in answer to its question. Using a public coin to keep the full root on a small fraction of the draws, with the same answer budget, would cost twice as much at this scale. Mixing a few independent indices with the true ones saves the factor two. The answer uses the same printed parity on the genuine and substituted pairs.

## Experiment and result

Use the [old complement experiment](what-one-reply-can-use-from-the-old-measurements.md) at parameter one. Hold a proper unique formula fixed and flip each old name independently in those clauses. Use all the other signed clauses of the genuine generator, including the protected measurements, every copy and auxiliary, a good core, the ordinary chain implementation and an order and signing fixed independently. The old word $X$ in the old coordinates is uniform. Write $Q$ for the entire early exterior, including the measurement rows. Use $D$ for the full exterior including $Q$. The late coefficients are still random given $Q$.

An old processor sees the old clauses and $Q$. It can keep a **random record** $T$ of arbitrary finite size. The receiver sees $D$ and can send any question. Its only subsequent old input is a reply drawn using the question and $T$. Thus for a fixed receiver tape and exterior the choice is among at most $R$ reports. Count every channel including latency. Equivalently allow arbitrary interaction after the late draw with at most $R$ possible return histories for each fixed exterior and receiver tape. All dependence on the old side is through $T$. Public coins $C$ are independent of the input. Use
```math
               I=I(X;T\mid Q,C)
```
in bits. Include every shared seed available across the stages in $C$. A coin **privately** used in generating the record is excluded from the conditioning, and cannot be used again unless retained. The receiver need not see any of $T$ directly. Sending the whole record fits the unrestricted reply case. Compare the [price of the whole conversation](charging-the-information-revealed-before-the-printed-parity-is-chosen.md), which also charges for transmitting the early measurements.

A report is a parity on the signed positions with a Boolean correction on at most a fixed $h$ positions. Use the [same reservation on the chosen support](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Write $S$ for the actual agreement sign and $A$ for its fresh mean. Each sign is zero on its own failure of distinctness. The fresh mean still counts when the genuine trial misses. Put
```math
 \begin{gathered}
 m=2^k,\quad N=m^2,\quad \sigma=\sqrt{k/N},\quad
 r=2k,\quad d=ML,\quad e=(d)_r/d^r,\\[0pt]
 U=-\mathbb E S/e,\qquad V=\mathbb E(A-S)/e .
 \end{gathered}
```
There are $N$ roots and $`m^{24}`$ measured suffixes per root. The high labels choose among $`512k\le M\lt1024k`$ groups of $L$ sites each. The real excess on distinct trials is $`U/2`$. Further public failures cost $`O(m^{-4})`$. Let $`\Lambda(D)`$ be the [best negative fresh mean of a pure report](a-polynomial-choice-at-the-best-fresh-address-score.md), including the hit indicator, and write $`U_0=\mathbb E\Lambda/e=\Theta(\sigma)`$.

For $`c\sigma\le\lambda\le1`$ with $c$ fixed positive and $`2\le R`$, put
```math
        K=\log_2(N\lambda),\qquad u_R=1-2^{1-R}.
```
Allow $`I\le\lambda K`$. Then the optimal genuine score satisfies
```math
               U_{\max}=U_0+u_R\lambda+o(\lambda).                    \qquad (1)
```
In the same model, **subject to** $`U\ge-O(\sigma)`$, the optimal positive contrast is
```math
         V_{\max}=\lambda\max\left(u_R,\frac K{2k}C_R(k)\right)
                          +o(\lambda).                              \qquad (2)
```
Here are the quantities used in (2).

* For fixed $R$ take $R$ functions $`f_i`$ on the $M$ groups with values in $`\{1-2a/L:0\le a\le L\}`$. On the **same** independent uniform high list $`H=(H_1,\ldots,H_r)`$ form $`F_i=\prod_j f_i(H_j)`$ and $`\alpha_i=(\mathbb E f_i(H_1))^r`$. Then $`C_R(k)`$ is the maximum of $`\mathbb E\max_i(\alpha_i-F_i)`$ over such profiles. For $`R=2`$ the [earlier two-mask formula](when-choosing-the-larger-contrast-loses-on-the-real-pair.md#the-cost-of-optimizing-the-centered-response) gives
```math
      C_2(k)=9/16-\tfrac14\min_{0\le j\le M/2}
            \big((1-2j/M)^r-1/2\big)^2+o(1).
```
* For $`R\to\infty`$, including an unrestricted reply, one can use $`C_R(k)=1+(1-2/M)^r`$ to vanishing error.

In particular for $`\lambda=\Theta(\sigma)`$ the first entry of the maximum in (2) suffices. Equations (1) and (2) are then attained simultaneously to the stated precision. Since $`K=k+O(\log k)`$ here, an increment $`b\sigma`$ of $U$ over the best fresh value, with fixed $`b\gt0`$, has sharp information cost $`(b/u_R+o(1))k\sigma`$. This is a marginal price at the indicated scale. It does not assert linearity at smaller costs.

The upper bounds grant arbitrary local computation and even the old word on its side. The polynomial attaining laws require the ability to obtain the canonical root index in polynomial time from the old side and early measurements. This is available on the earlier parity sources. For a signed print alone, [recovering the early question and key partition](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout) uses the erased exterior. The resulting root index is a function of the old coordinates and early data alone. The information model gives the old side the early measurement layout. We have no general algorithm for obtaining the index on arbitrary unique sources. No restriction on an unrestricted joint reader follows.

## Why there are two prices in the proof

[Cai and Zhu, version 1, Theorem 5.1](https://arxiv.org/pdf/2611.02684v1#page=16) relates prediction of a finite-field inner product to two divergences up to a universal additive constant. At the target scale even the **whole** budget here tends to zero. We work under the actual old and late law. [Harsha, Jain, McAllester and Radhakrishnan, Lemma I.5 and Section IV](https://www.tcs.tifr.res.in/~prahladh/papers/HJMR/HJMR2010.pdf#page=2) compare sampling a correlated value to coding an accepted index. Here we count every acceptance with its original weight to apply the [partial subset estimate](choosing-how-much-of-the-retained-bin-to-report.md#a-partial-input-bound) even on a very small part of the input.

Given $`Q,C`$, take the product of the marginals of $`X,T`$ as reference. Keep the original kernel for generating the late data and applying the reply rule. Write $`\mathbb E_0`$ for this experiment including the ordinary outer averages and define
```math
      d_t(x)=\Pr(T=t\mid X=x,Q,C)/\Pr(T=t\mid Q,C)
```
on positive marginal atoms. Use $w$ for this ratio evaluated at the random input. The marginal of $`(T,D,C)`$, hence of the selected report together with the exterior, is identical under both laws. The old input seen when evaluating that report changes.

Decompose $`w=1+(w-1)`$. Only the excess over one is charged at a large ratio. Choose a sufficiently large fixed integer $a$ as specified below, and set
```math
           D_0=N\lambda/k^a,\qquad D_1=N/k^a .
```
These exceed four for large $k$. Split $`(w-1)`$ above $`D_0`$ into the three ranges ending at $`D_1,m^{10},\infty`$ in that order. Let $`\delta_1,\delta_2,\delta_3`$ be their reference masses weighted by $`w-1`$. Then
```math
          K\delta_1+2k\delta_2+10k\delta_3\le(1+o(1))K\lambda,\qquad
          \delta_1+\delta_2+\delta_3\le(1+o(1))\lambda .               \qquad (3)
```
Indeed $`I=\mathbb E_0[w\log_2 w-(w-1)\log_2 \exp(1)]`$. This integrand is nonnegative everywhere and above one is at least $`(w-1)(\log_2 w-\log_2\exp(1))`$. See [pay](../lean/BiasOnRareRootRecords.lean). The losses of $`O_a(\log k)`$ per unit mass are negligible against $K$. On the other hand the diagonal contribution of $`w\log_2 w`$ alone can exceed the entire information. Copy a uniform symbol of sixteen with probability $`1/5`$ and draw afresh otherwise. The diagonal ratio is four and its contribution is half a bit. The true cost is $`1/2+(3/4)\log_2(4/5)`$.

## The baseline and small ratios

Write $B$ for the fresh mean of the selected **pure linear part** and $J$ for its ideal mean on independent high and low visits and uniform initial vector, including the distinctness indicator. These depend on the selected report. The [uniform comparisons](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines) and the [smaller central recurrence base](choosing-how-much-of-the-retained-bin-to-report.md#a-partial-input-bound) give, uniformly except on a draw of probability $`O_h(m^{-4})`$,
```math
 \begin{gathered}
 J\ge-O(m^{-8}),\quad |B-J|\le C_h\sigma,\quad -B\le\Lambda,\quad
 |A-B|\le(C_h/k)(|B|+\sigma).
 \end{gathered}                                                       \qquad (4)
```
Under the reference law the means of $S$ and $A$ agree up to negligible error. In fact, for each correction support the [hidden early readings](one-old-reply-to-a-choice-of-affine-rows-on-the-measured-address.md#why-an-arbitrary-old-cell-can-be-replaced-by-affine-slices) consist of at most $h$ affine bits of the old word independent of the reserved rows in their construction. They and the measured address determine every tap given the exterior. A partial XOR containing the reserved answer uses the final sum and the complementary partial sum. With probability $`1-2^{-\Omega(n)}`$, every such address map has full rank even modulo the corresponding hidden rows. Here $n$ is the old arity. Condition separately on the nonreserved rows for each support and use a union bound over polynomially many supports and row combinations. Thus under the product law, for the **selected** report, conditional on the hidden early readings the actual address is still uniform. The independent replacement has exactly this conditional law. The cut is held fixed in this comparison.

We need the following weighted consequence of the subset estimate. Let $`g(x,t)\ge0`$ depend only on early data, public coins and the indicated arguments. Suppose $`g\le P`$ for a power of two $`2\le P\le 2N`$ and $`\mathbb E_{0,t}g(x,t)\le1`$ for each old word, where only the marginal record is averaged in this last expression. Set $`\delta=\mathbb E_0 g`$. Then
```math
   |\mathbb E_0 g(S-J)| \le
     C_h\sqrt{\delta P k/N}
       +(C_h/k)\mathbb E_0 g|J|+O_h(m^{-4}).                         \qquad (5)
```
Take $P$ records independently with their marginal probabilities. Accept each one with probability $`g(x,t)/P`$ using separate uniforms. Evaluate each accepted entry with its actual conditional reply rule. The expected **sum** is exactly the left expression before the absolute value. There is no division by the probability of an acceptance.

Freeze the records and uniforms before the late data. For the $j$-th acceptance in order keep only its array index, on the subset where it exists. The receiver could be given this index in full. This is a partial input with at most $P$ possible retained values. Its expected old mass is at most $`\delta/j!`$, since for a fixed old word the expected count $p$ is at most one and the expected number of $j$-subsets of accepted entries is at most $`p^j/j!\le p/j!`$. Apply [the partial input bound (2)](choosing-how-much-of-the-retained-bin-to-report.md#a-partial-input-bound) with at most $P$ actual reports once the exterior and all reply tapes are fixed. Jensen and the summability of $`1/\sqrt{j!}`$ prove (5). If $P$ exceeds $N$ by a factor of two, use two batches of $N$ with the original acceptance probabilities and sum their bounds. Only $`P\le N`$ is needed asymptotically.

Apply (5) separately to both signs of $`w-1`$ through ratio four with $`P=4`$. The sum of the masses there is at most $`\min(2,\sqrt{2(\ln 2)I})`$ by Pinsker. Thus the first errors in (5) are $`o(\lambda)`$, including when $`\lambda=\Theta(\sigma)`$. Above four through $`D_0`$, use the power of two just covering $`D_0`$ and $`\delta=O(I)`$ by the nonnegative integrand in (3). The first error is $`O(\lambda k^{1-a/2})`$. The relative errors together cost at most
```math
       (2C_h/k)\,\mathbb E|J|,
```
since the selected linear report and exterior have their actual joint law also under the reference. For $A$ the same comparison follows from (4), since the absolute masses through $`D_0`$ times $`\sigma`$ are $`o(\lambda)`$.

In upper bounds we may now take $`U\ge-O(\sigma)`$. For (1) a worse rule is already covered. In the decomposition of $`\mathbb E S`$ the reference term is $`\mathbb E J+O_h(\sigma+\mathbb E|J|/k)`$ by (4). The weighted small terms have their indicated $J$ contribution exactly canceling the weighted $J$ terms above $`D_0`$ since $`\mathbb E_0(w-1)J=0`$. The latter terms have magnitude $`O(\lambda)`$ by (3). This proves
```math
             \mathbb E |J|=O_h(\lambda).
```
Consequently all the small terms in $V$ are $`o(\lambda)`$. In $U$ the reference contribution is at most $`U_0+o(\lambda)`$ by (4). For the small excess terms in $U$, the negative of their $J$ contribution could still be positive, because they cancel the **positive** $J$ contributions on the tails. We must keep that cancellation in the upper bound. Equivalently, do the following more precise calculation.

For any signed part of the excess measure through $`D_0`$, (5) lets us use $B$ instead of $J$ at error $`o(\lambda)`$. Combine with the reference. For each fixed $`(Q,C,T,D)`$ the reference expectation over $X$ of $w$ equals one. Removing the large ratios' excess leaves a **nonnegative** weight at most one after this averaging. Hence the total contribution of the reference and all small terms to $`-\mathbb E S`$ is at most $`\mathbb E\Lambda+o(\lambda)`$. This step does not require a small fresh score at every large ratio.

## Bounds used on each larger range

Use $`g=(w-1){\bf1}_{\rm range}`$ and $`\delta=\mathbb E_0 g=O(\lambda)`$. Integrating the marginal record gives a weight $`v(x)=\mathbb E_{0,t}g(x,t)\le1`$. It is fixed before the late draw. We record the estimates used for this weight and separately for fixed records.

* For $v$, let $`b_z`$ be the mass at root $z$ on the uniform old input with this weight. Each $`b_z\le1/N`$ by full rank. Their sum has expectation $`\delta`$. Thus for any family of $`\exp(O(k\log k))`$ functions of one high list bounded by a constant, the expected maximum absolute centered error of the weighted sums is at most
```math
                     k^{a_0}\sqrt{\delta/N}=o(\lambda)                \qquad (6)
```
for a sufficiently large fixed $`a_0`$. Indeed the high lists are independent through order $`\Theta(k)`$. For one function a centered weighted sum has norm at that even order at most $`C\sqrt k\,\|b\|_2`$ by the bounded independent moment bound, since the moments agree. Take the same norm for the maximum, paying the number of functions to the reciprocal order. Use $`\sum b_z^2\le(\sum b_z)/N`$. The argument permits maxima of any fixed number of profiles evaluated at the **same** list. It also applies to increments times any selection event depending just on the exterior and independent tapes, by bounding absolute error first.
* For a fixed record $t$ use the actual weights $`g(x,t)`$. If $`g\le D_1`$, the same argument bounds the mean **square** of the maximum centered high error, integrated over records and early data, by $`k^{2a_0}D_1\delta/N`$ since now $`b_z\le D_1/N`$. Choose $`a\gt2a_0+10`$ in (3). Use the maximum over individual pure diagonal profiles, of which there are $`(L+1)^M`$. A pure parity on the upper triangle has a [convex representation](a-polynomial-choice-at-the-best-fresh-address-score.md#the-array-reduction) by diagonal masks after initial-value averaging, with weights common to every address. Thus this estimate is also uniform for single pure reports. This use of a maximum precedes averaging over records, without a union over the alphabet of $T$.
* Before either calculation one can replace the low data by their independent expectation, conditional on the high list, at total error $`o(\lambda)`$. For fixed $t$ this assertion assumes $`g\le m^{10}`$. At the $`m^{26}`$ measured points the weights have sum $`b=\mathbb E_x g(x,t)\le1`$ and individual cap $`m^{10}/m^{26}`$. For a pure report we can first average over old inputs at each point since the reading depends only on that point. The low labels and initial vector use independent evaluations through order $`2k^5`$. At even order $`2k^4`$, simultaneous replacement for the $`2^{O(k^4)}`$ pure array masks costs at most $`Ck^2`$ times the Euclidean norm of the weights in that moment norm. Even summing absolute errors separately for the $N$ roots costs at most $`Ck^2\sqrt{N b m^{-16}}`$ by Cauchy. For $v$ use the smaller cap $`m^{-26}`$. The same estimates apply to the hit indicator and the indicator of any fixed site being hit.
* For fixed $t$ with $`g\le m^{10}`$, strip all corrections on this range at cost $`o(\lambda)`$ in mean absolute score change. The answer, hence the chosen support, is independent of the remaining choice of $x$ for fixed record, exterior and tapes. The change of the score requires a visit at one of $`O_h(1)`$ array vertices by the [visible-site rule](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). After the last low comparison the cost is at most $`C_h\max_i j_i/L`$ at a root with high counts $`j_i`$. Its high-list expectation is $`O_h((\log k)/k)`$ by a binomial tail and a union over $M$ groups. Use this envelope before selecting the report. Its integrated cost is $`o(\delta)`$. For the fresh score one can simply use (4).

For ranges one and two, the normalized contribution to $U$ is at most
```math
                          u_R\delta+o(\lambda).                       \qquad (7)
```
For fixed $R$ use all the allowed pure reports at once. The product of the readings for a subset, restricted to hits, is the reading of the XOR mask on a hit. For the empty subset use the hit indicator. Apply (6), the low comparison and the convex representation to its mean under $v$. The independent expectation including hits is bounded below by $`-O(m^{-8})`$ for every nonempty subset by (4). This is **approximate** nonnegativity. Conditioning on distinctness can give a negative value even at even order. For example a balanced sign population has conditional moment $`(-1)^k\binom{d/2}k/\binom d{2k}`$. At $`d=32,k=5`$ it is $`-7/103385`$. Expanding the all-positive indicator gives hit mass at least $`2^{-R}e\delta-o(\lambda)`$ there. No choice of reply can avoid it. Total hit mass is $`e\delta+o(\lambda)`$, proving (7). The proof also applies to rules used only on some exteriors, replacing $`\delta`$ in the main term by their integrated weighted mass. For $`R\to\infty`$ use just the total hit bound.

On range three, for fixed $R$ the correction can still be removed under $v$ by the union over the $R$ supports and the low comparison with weight $v$. Thus (7) continues to hold. With growing $R$ just use the hit bound. Even if all suffix information is used, the normalized contribution to $V$ on range three is at most $`2\delta+o(\lambda)`$, since $A$ is bounded above by the fresh hit mass $`e+O_h(\sigma)`$ on the good event. One can use (4) for the empty parity. The weight $v$ is bounded by one even on exceptional exteriors. Equations (3) and (7) give (1)'s upper bound.

## Contrast from a partially revealed record

On range one, the contribution to $V$ is also bounded by (7). To see this, keep the fixed list of at most $R$ options at each exterior and receiver tape. Call an option inexpensive when $`J\le1/k`$. The probability of selecting an expensive one, even on the full law, is at most $`O_h(k\lambda)`$ by the estimate on $`\mathbb E|J|`$. This is also its probability under the product reference because selection depends on the record and exterior.

On this event either replace the expensive choice by an inexpensive one or decline the entire exterior if it has no such option. For each fixed $t$ and exterior, the contribution of a report to the numerator of $V$, after removing the correction and using $J$ for the fresh mean, is a **centered weighted error** on old inputs. The fresh replacement alone costs $`O_h((\sigma+1/k)\delta)+O_h(m^{-4})`$ on this range by (4). The integrated mean square bound above and Cauchy show that either an omitted or a replacement pure report on the expensive event costs at most
```math
 C_h\sqrt{k\lambda}\, k^{a_0}\sqrt{D_1\delta/N}
                +o(\lambda)=o(\lambda).
```
On retained exteriors always use an inexpensive option now. Its $J$ contribution is bounded by $`\delta/k`$. Apply (7) to this altered real choice on the retained exteriors. Using the unconditional hit bound just on the inputs where an inexpensive option **was** chosen would not justify (7).

## Contrast from a more revealing record

On range two we have the stronger bound
```math
                       C_R(k)\,\delta+o(\lambda).                     \qquad (8)
```
After the low comparison at each record, the best return is bounded by allowing the best of the options **at every root**. The error was bounded in absolute value before taking this maximum. Now average over records to recover the weights of $v$. Use (4) for the fresh mean and the convex representation for the pure reports. The weighted maximum of centered differences is convex in the complete collection of report tables. We may thus take one diagonal profile per option, using its same profile in $J$ and in the low expectation at every root.

For fixed $R$, (6) applies directly to that maximum. With $H$ an independent list, a diagonal mask of profile $f$ has low expectation within $`O(k^{-1/2})`$ of $`e\prod_j f(H_j)`$ in mean absolute error by [the repeated-visit calculation](when-choosing-the-larger-contrast-loses-on-the-real-pair.md#the-information-left-at-a-root). The independent mean is within the same error of $`e\alpha`$. This proves (8) for fixed $R$.

Here is a bound uniform in an arbitrarily large reply alphabet. Orient a diagonal mask to have nonnegative mean sign over all sites. Complementing the mask leaves its sign on hits unchanged. Let $p$ be the **largest fraction** of negatives in any group and $`p_H`$ the chance of a hit at $H$. The normalized ideal mean $`J/e`$ is at most $`(1-2p/M)^r+O(k^{-1/2})`$. Write $`j_i`$ for a group count on this list.

Conditional on a hit the low draws within a group are without replacement. If $`\max_i j_i\le(\log k)^2`$, each group's signed factor differs from the corresponding power of its mean sign by at most $`O((\log k)^4/L)`$ by coupling on a repeated position. Every factor lies in $`[-1,1]`$. A negative product requires **some negative factor**, so its negative part is at most
```math
                     (2p-1)_++O((\log k)^4/L).
```
This is a one-factor error, even for a profile chosen after seeing the list. In expectation $`|p_H-e|=O(k^{-1/2})`$ by the same repeated-visit estimate, and the maximum-count exception has vanishing probability. Both are mask independent. Thus the normalized contrast is bounded up to the stated errors by the maximum on $`[0,1]`$ of
```math
              (1-2p/M)^r+(2p-1)_+\le 1+(1-2/M)^r .
```
The left side is convex in $p$. This gives (8) for growing $R$. It applies also to the product-model optimum.

Finally for fixed $R$,
```math
                         C_R(k)\le 2(1-1/R).
```
For a maximizing selector let $`q_i`$ be its probability of choosing report $i$. The centered contribution of that option is at most $`2q_i(1-q_i)`$ by comparing its selected and unselected means in $`[-1,1]`$, as in [covariance](../lean/BiasOnRareRootRecords.lean). Sum and use Cauchy. When $`\lambda=\Theta(\sigma)`$, the price factor $`K/(2k)`$ tends to half and $`1/R\ge2^{1-R}`$. On range three twice the information factor $`K/(10k)`$ is at most $`2/5`$ for all budgets. Equation (3) gives the upper bound in (2).

## Recovering the marginal price by hiding the true indices

First take the default pure report with negative fresh mean within $`O(k^2m^{-13})`$ of $`\Lambda`$ on a typical draw, by [the bounded minority enumeration](a-polynomial-choice-at-the-best-fresh-address-score.md). It can be chosen after erasing the old clauses. The old processor uses only the canonical root index. Keep this index with probability $q$, a fresh uniform index with probability $s$, and a null mark otherwise. The choice between a true and a fresh index is private and **discarded**. Take
```math
     q=(1-k^{-1/2})\lambda,\qquad s=1/k ,
```
with downward dyadic rounding of negligible size. The record has only $`N+1`$ possible states. Since the index is uniform on a full-rank map, the price in bits is
```math
       (q+s/N)\log_2\frac{Nq+s}{q+s}
       +s(1-1/N)\log_2\frac{s}{q+s}
       \ \le\ (q+s/N)\log_2(1+Nq/s)
       \ \le\ \lambda K .
```
Indeed the last logarithm is at most $`K+O(\log k)`$. Suppress retention on rank failure. There is no hidden shared seed giving the receiver a way of recognizing the true branch.

Draw $`R'-1`$ independent uniform group masks, where $`R'=\min(R,k)`$, in addition to the default. For every index send the old side the first alternative which is negative on that root's group change, using the default if none. Return only the table entry indexed by the record, and always the default on null. These masks lift directly to printed diagonal sites. On a genuine distinct point with the correct root, the alternatives all fail with probability $`2^{1-R'}`$, independently of the default. Thus the conditional gain on the true branch is given by a win at every point with probability $`u_{R'}`$, using the default on the remaining trials. This is a statement conditional on the table with nonzero group changes, before drawing the alternative masks.

The chosen alternative has expected absolute fresh mean $`O(\sigma)`$. For a uniform group mask, averaging the **signed** ideal mean over masks gives the probability of distinct hits and zero group change. A zero change requires a pairing of the $r$ visits, of probability at most $`(r/M)^{r/2}`$ by a union bound. The negative part of every ideal mean is negligible by (4), so the average absolute ideal mean is negligible as well. Conditional on being the first successful alternative at a fixed nonzero change, its density relative to one uniform mask is at most two. Apply (4) for its fresh mean. The default itself has absolute fresh mean $`O(\sigma)`$. The sham and null choices use no old information and have zero contrast, with real loss relative to the default at most $`O(s\sigma)`$ in total. Consequently
```math
         U=U_0+q u_{R'}+O((q+s)\sigma)+o(\lambda),\qquad
         V=q u_{R'}+o(\lambda).
```
The sign of the default is averaged with its actual frequency on hits throughout. Since $`u_{R'}=u_R+o(1)`$, this proves (1) and jointly attains the first entry in (2). Decoys alone should not be scored as failures. With probability $`1/N`$ a decoy matches the genuine index.

## The more expensive contrast

Use a public coin before retention to reveal the root on the old side with probability $`\lambda K/(2k)`$, otherwise retain nothing and just use the default. Condition on that coin in the price. On the active branch the old side keeps only the true index and can return the optimal one of the $R$ choices in a supplied table. It need not reserve a distinct answer for nondisclosure. The information is at most $`\lambda K`$. We need a polynomial routine and nonnegative genuine performance on this branch.

For growing $R$, select $`\min(M,R-1)`$ groups and use their individual masks. At a root choose a group with odd count if possible. Use the default otherwise. The expected number of available groups visited exactly once grows, and its variance divided by its squared mean tends to zero. In fact the probability for one group is $`(r/M)(1-1/M)^{r-1}`$ and for two groups it is $`r(r-1)M^{-2}(1-2/M)^{r-2}`$, differing from the square by $`O(1/k)`$. Some odd count thus occurs with probability tending to one, also conditional on hits since $e$ stays bounded below. The genuine sign is then negative. The individual fresh means divided by $e$ are $`(1-2/M)^r+o(1)`$ simultaneously by (4) and the repeated-visit estimate. This proves the growing-alphabet formula. The same construction works with just the product model.

### A fixed alphabet

For fixed $R$, the maximum defining $`C_R(k)`$ can be reached by profiles with bounded
```math
                  W_i=\sum_j(1-|f_i(j)|)/2.
```
To see this, remove one option for now and write $Z$ for the maximum centered score of the others. Compare including a zero function to including a whole-group parity drawn uniformly. Put $`a=2^{-R-4}/R`$. The event where **every** other product of majority signs is positive has probability at least $`2^{1-R}`$. Indeed every XOR of these majority patterns has a nonnegative sign mean on independent visits by even order. Resolve ties deterministically. When $`\alpha_i\gt1-a`$ the probability that $`F_i\lt1/2`$ is at most $`2a`$. Hence $`Z\le1-a`$ with probability at least $`2^{-R}`$. The group change is nonzero off a negligible set. On this set the random whole-group parity can give a centered score at least one with probability half. Its centered mean at each fixed nonzero change is nonnegative, so by convexity there is no loss in the other cases compared with including zero. The expected gain is bounded below by a fixed positive constant. Yet the option removed originally has expected absolute centered value at most $`2\exp(-2r W_i/M)`$. This bounds $`W_i`$ at an optimum by a constant depending only on $R$.

Thus enumerate lists of $R$ such profiles, using the first sites of each group for the minority. Their number is polynomial since each profile uses only $`O_R(L)`$ minority units, and $`L,M=O(k)`$. On the exterior, tabulate the actual mean reading per root, averaging over all measured suffixes including the hit indicator. Center by the global average. Choose the tuple and return table maximizing that contrast at uniform roots. The [physical table construction](when-choosing-the-larger-contrast-loses-on-the-real-pair.md#transmitting-the-rule-in-the-recovered-coordinates) gives exactly these averages using one row per key of the erased projection with equal key weights. The low estimate and (6) at unit total mass make the empirical optimum equal to $`C_R(k)+o(1)`$ in normalized units with probability tending to one. This only needs uniform convergence of the maximum for each fixed tuple. Each displayed table entry of the return rule can be found without knowing the actual root.

Here are checks on the real performance when optimizing the centered objective. For $`R=2`$ use directly the known construction with the sparse and balanced masks in the [two-mask formula](when-choosing-the-larger-contrast-loses-on-the-real-pair.md#the-cost-of-optimizing-the-centered-response). Choosing a greater centered score on one sign pair always takes the negative of two differing signs, so the genuine gain tends to within $`o(1)`$ of $`(1-\rho-\alpha-\beta)/2`$ in that notation, bounded away from zero.

For $`R\ge3`$, one can attain at least $`u_R`$ in the product model using independent balanced coordinates on the $M$ groups. This is possible for large $k$ since $M$ is a power of two. For any product-model choice, or the empirical root-table choice with vanishing error, let $`q_i`$ be the chance it selects $i$, $`p_i`$ the probability that option $i$ would give a negative sign and $`z_i`$ the probability of both events. Use the actual joint table conditioned on hits for the empirical version. There is one qualification. The empirical centering term is weighted by the selection frequencies at **uniform roots**. The difference from weighting by the frequencies given a hit is $`o(1)`$ because the average absolute discrepancy of the per-root hit rates from $e$ tends to zero. This follows from the low comparison and the estimate on $`p_H`$ and does not require uniform convergence at every root. In the product model choose a sign of conditional mean $`F_i`$ at each high list.

Put $`b=\sum z_i`$. The two scores on the active branch, up to vanishing errors, are
```math
                 2b-1,\qquad 2\left(b-\sum q_i p_i\right).
```
If $`b\le1/2`$, with $`z=\min_i z_i`$, Cauchy gives
```math
 \begin{aligned}
   \sum q_i p_i&\ge\sum z_i^2+(1-b)z\\[0pt]
       &\ge z^2+(b-z)^2/(R-1)+(1-b)z\ge b^2/(R-1).
 \end{aligned}
```
See [nonnegative](../lean/BiasOnRareRootRecords.lean). Thus the contrast is at most $`1-1/(2(R-1))\le u_R`$, with strict deficit bounded away from zero if $b$ stays below half by a fixed amount. This ensures $`U\ge-o(1)`$ on the active branch. To enforce the stated constraint exactly, if the chosen empirical genuine mean is adverse, mix the rule with the balanced choice just described until reaching nonnegative real score. The balanced choice has real gain bounded away from zero on a typical draw. Its required mixing weight tends to zero. Both computations use the uniform key table, with exact weights for misses. If necessary decline to a uniform mask.

All displayed laws use polynomially many calculations for a fixed answer bound or the explicit growing-alphabet rule. Use efficiently specified budgets for uniform attainment, rounding probabilities down to a mesh of width below $`m^{-8}`$ and keeping the information bound. The profile counts above and in the default algorithm supply polynomial caps. Keep the [public recovery cutoffs](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout), validate the format and use fair fallback on malformed or exhausted computations. This accounts for work on every signed input except for the explicitly assumed recovery of the old index, which is separately capped on sources where that step is available.

## What the signed calculation checks

The [finite replay](../experiments/revealing_or_hiding_a_rare_root_in_the_retained_old_record.py) runs the erased-table procedure on the smaller eight-root chart. All 32 old variants come from actual sign flips on the old clauses. It keeps only the three index readings computed by the earlier old parity routine. The physical input has 1,236,892 names, 5,118,749 clauses and both signed words verified in the original shuffled layout. Here the best group mask is 36 with normalized score $`3/4`$. This is a reduced test with all hits and is outside the asymptotic parameter range.

For every one of 256 alternate group masks and each of nine possible stored symbols, the byte question uses just one returned bit. All 73,728 selections were checked. The genuine scores on null, matching and incorrect records are $`3/4,7/8,3/8`$. Their contrasts are $`0,7/16,-1/16`$. Thus with $`q=1/8`$:

| Sham probability | Information in bits, rounded | Genuine score | Contrast |
| --- | ---: | ---: | ---: |
| $0$ | 0.37500 | $`49/64`$ | $`7/128`$ |
| $`1/8`$ | 0.19577 | $`93/128`$ | $`7/128`$ |
| $`7/8`$ | 0.06506 | $`63/128`$ | $`7/128`$ |

The first comparison omitted the accidental true index in the predicted sham score. The added term is $`s/16`$ here, checked in [decoy](../lean/BiasOnRareRootRecords.lean). Two independent alternatives and one default give real score $`15/16`$ and contrast $`21/32`$ on the true branch. Choosing the first changed group there gives contrast $`33/32`$. Reproduction uses

```sh
python3.13 -B experiments/revealing_or_hiding_a_rare_root_in_the_retained_old_record.py
```

The [scalar and finite inequalities](../lean/BiasOnRareRootRecords.lean) and the [subset estimates](../lean/SelectingRootSubsets.lean) were checked with Lean 4.19 at trust zero using only the standard axioms. The asymptotic comparison and the applicability of the model to the generated data are handwritten. This prices the indicated interface under independent old flips. It neither supplies an arbitrary old answer nor rules out algorithms using the whole signed input jointly.
