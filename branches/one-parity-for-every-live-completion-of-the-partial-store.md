# One parity law for every live completion of the partial store

December 17, 2026. BIAS, family 947, r1875.

The [premeasurement bound](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md) is sharp up to an additive constant on the original dense distribution if work after the message is unrestricted. A shorter sampling calculation attains the same leading term with a uniform polynomial clock **after** preparing the message.

Fix any positive rational $B$. Let $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, $`d=2^{\lceil\log_2 k^2\rceil}`$ and use parameter one. Before the fresh measurements, store the old word except for $l$ fixed sites. The two results for large $k$ are

| Missing bits $l$ | Worst case work after storage |
| --- | --- |
| $`2k+\lfloor 3\log_2 k\rfloor-O_B(1)`$ | $`2^{O(k^4)}`$ |
| $`2k-O_B(1)`$ | Polynomial in the full printed size |

On each row, for any fixed old word, with probability tending to one over the other generator data the procedure has separation probability at least
```math
                         \frac12+B\frac{\sqrt k}{ m }                     \qquad (1)
```
on **every** distinct-hit address represented by a completion of the store, simultaneously. The same law has substituted sign of magnitude $`o(\sqrt{k}/m)`$. There is no need to learn which candidate is correct. The high-probability statement gives the corresponding unconditional signed contrast of order at least $`B\sqrt{k}/m`$ by a check and a fair fallback. It also applies after conditioning on a promised genuine print with distinct hits. The shift by $`O_B(1)`$ in each line is a sufficiently large constant fixed before the draw.

Only the old bits retained in the message are available to the final reader. Obtaining them may require arbitrary preprocessing. The calculation neither gives such a polynomial-time processor for general old clauses nor works on every exterior. Its first line also uses a longer clock. Thus it gives no class conclusion.

## The list, the physical sign and the test on one draw

Use the [same old erasure and incidence recovery](a-larger-signed-gap-from-three-crossing-sums-on-the-changed-array.md#what-information-is-available) on the signed clauses. Each completion gives a key and a table entry with the array change and its diagonal. This is a table on the *erased* formula. The stored old sites in physical order and the exterior suffice to construct it. Denote the full list length by $`T=2^l`$. Retain the $M$ candidates of full diagonal weight $`r=2k`$. This is exactly the event of distinct full labels. We call these entries live. It need not be true that their corresponding old assignments satisfy the erased clauses.

With probability tending to one, the $T$ addresses are distinct. The fresh map on the omitted sites has full column rank except with probability at most $`2^{l-26k}`$. Also $`M\ge T/100`$ with probability tending to one. Indeed each candidate passes with probability $`p_*=(d)_r/d^r`$, whose lower limit is at least $`e^{-2}`$. For two different candidates the root collision probability is $`2^{-2k}`$. Off collision, independent high lists and independent low labels give both passes with probability $`p_*^2`$. Thus the variance of the passed proportion tends to zero. These arguments precede any conditioning on success of the other public tests.

Give a nonsingular alternating binary $d$-by-$d$ matrix $A$ its physical parity by masking each edge position with its entry and using no diagonal and no correction. At live candidate $i$ let $`\delta_i`$ be the toggle vector and $`v_i`$ the initial latent vector. Put
```math
 q_A(v)=\sum_{s\lt t}A_{st} v_s v_t,\qquad
 X_i(A)=(-1)^{q_A(\delta_i)+(A\delta_i)\cdot v_i}.
```
This sign is evaluated directly on the edge change. The latent vectors and site orientation are used in the analysis. Neither is a supplied input. A permutation in the recovered site order induces a simultaneous congruence on the matrices. The uniform distribution on nonsingular alternating matrices is invariant under it. In particular the recovery order need not have been independent of the data.

Fix the measurement and index data, leaving the initial latent values fresh. The latter are independent uniform through any $`K=2k^5`$ distinct measured points by [the original evaluation law](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). For a fixed matrix, the $M$ signs are fair through that order since no $`A\delta_i`$ vanishes. For two matrices $`A,B'`$ the pairs of signs are likewise independent across any $K$ such points. The two components at the same point are independent except on
```math
                       I=\{i:(A+B')\delta_i=0\}.
```
On $I$ the two signs have a deterministic ratio.

We require the weighted average of the signs at **each** retained candidate to be negative by a stated amount. The reader checks this explicitly for the proposed finite law before using it. It declines to a fair mask unless all tests pass. This check is independent of the unrevealed old bits. The proof of its cost will keep the correlation between the trials of different matrices on the same actual print.

## Exact weights at independent signs

Take a positive integer $j$ with $`4j+2\le K`$. In both applications $`j=O_B(k^4)`$ and $`M\ge T/100`$. For a sign vector $x$ of length $M$ set
```math
  R=\lceil\sqrt{jM}\rceil,\quad s(x)=\sum_i x_i,\quad
  W(x)=(R-s(x))^{2j},\qquad H(x)=W(x)/\mu .
```
Here $`\mu`$ is the mean of $W$ on fully independent signs. Use the integer $W$ for sampling. Normalization by $`\mu`$ is for analysis only.

For independent signs put $`a_t=\mathbb E s^t`$. At even $t$,
```math
              (t+1)(M-t)a_t\le a_{t+2}\le (t+1)M a_t.
```
Each contributing word has even counts. To upper bound, select a partner for the last symbol and delete the pair. For the lower bound append a new last symbol absent from the original word and put its unique partner in any of the other slots. This can be reversed uniquely.

Let $`D_t=\binom{2j}t R^{2j-t} a_t`$ on even orders $`0\le t\le2j`$, extended by zero beyond. With these weights summing to $`\mu`$, set $`u=2j-t`$. Then
```math
 j(t+2)D_{t+2}\le u(u-1)D_t,\qquad
 j(2j-\mathbb E u)\le\mathbb E u(u-1)\le2j\mathbb E u.
```
The last two expectations are under the normalized weights. In particular $`\mathbb E u\ge2j/3`$. By exchangeability and the lower count above,
```math
 \begin{aligned}
 \lambda&=-\mathbb E x_i H(x)
  =\frac{\sum_{t\ {\rm even},\ t\lt 2j}
       \binom{2j}{t+1}R^{2j-t-1}a_{t+2}}{M\mu}\\[0pt]
 &\ge\left(1-\frac{2j}{M}\right)\frac{\mathbb E u}{R}
 \ \ge\ \frac16\sqrt{\frac jM}.
 \end{aligned}                                                         \qquad (2)
```
The last inequality uses $`M\ge4j`$ and $`R\le2\sqrt{jM}`$. The same expectations hold for each fixed matrix on the supplied list, averaging the fresh latent data.

## When two matrices see the same signs

Write $`H_0=H`$ and $`H_i(x)=x_i H(x)`$ for the marked statistics. For every subset $D$ of the sign indices the uniform Walsh coefficient satisfies
```math
                  |\widehat H(D)|\le \theta^{|D|},
                  \qquad \theta=2j/R.
```
To see this, expand the power as a word of length $`2j`$ in the constant and the $M$ signs. For a surviving term mark one occurrence of each index in $D$. Replace those marked slots by the constant. The resulting word contributes positively to $`\mu`$. Specifying the marked slots in order costs at most $`(2j)^{|D|}`$ and the old absolute weight is the new one divided by $`R^{|D|}`$.

For fixed $`A,B'`$ the covariance of statistic $`H_i`$ on the two sign vectors has absolute value at most
```math
 \sum_{\varnothing\ne D\subseteq I}\widehat H_i(D)^2
   \le (1+\theta^2)^{|I|}-1+
                      \mathbf1_{\{i\in I\}}(1+\theta^2)^{|I|}.             \qquad (3)
```
At index zero the indicator is zero. In fact unequal Walsh indices have product mean zero. The surviving equal indices are subsets of $I$ and their product sign is fixed. The two expansions taken together use at most $`4j+2`$ points. For a marked index toggle its membership in $D$ when bounding the coefficient. Terms omitting it have at most the old bound since $`\theta\le1`$. Terms containing it can lose the factor for that one index. In particular (3) is always at most $`2e^{4j}`$. This argument uses the true paired evaluations even when the individual signs are independent within each matrix.

## Two ways to make the covariances small

For a uniform nonsingular alternating matrix, the image of any nonzero vector is uniform among the $`2^{d-1}-1`$ nonzero vectors perpendicular to it. In coordinates taking that vector to the first basis vector, the first column below the diagonal is uniform nonzero, by invariance under invertible transformations of the remaining coordinates. In the original coordinates the dual change of basis preserves this assertion. Nonsingularity itself costs only a constant probability. Pivot on a nonzero first column, clear the first two rows by congruence and use the uniform independent alternating restriction to the remaining coordinates. Thus the probability is
```math
                 \prod_{j=1}^{d/2}(1-2^{1-2j})\ge1/3 .
```
For independent nonsingular $`A,B'`$ and **every fixed** list of nonzero changes,
```math
           \Pr[i\in I]=(2^{d-1}-1)^{-1},\qquad
           \mathbb E|I|=M/(2^{d-1}-1).                                 \qquad (4)
```
Here index zero is excluded. If $`j=k`$, multiply the bound $`2e^{4j}`$ by the chance of a nonempty intersection using (4). The resulting mean covariance bound is $`2^{-\Omega(k^2)}`$.

For $`j=\lfloor c k^4\rfloor`$ with a sufficiently small absolute $c$, a rare large intersection could cost more than (4) can pay. We use the following property of the actual list.

**Subspace test.** For some absolute $`\epsilon\gt0`$, with probability tending to one, no subspace of dimension at most $`\epsilon d`$ contains more than $`M/k^6`$ live toggles counted with multiplicity.

Write $G$ for the number of high groups and $L$ for their common size, so $`512k\le G\lt1024k`$ and $`d=GL`$. For any index set of at most $`\epsilon d`$ sites, call a group heavy if at least $`L/4`$ of its sites are in the set. There are at most $`4\epsilon G`$ such groups. With probability tending to one, simultaneously for every possible set of at most $`4\epsilon G`$ groups, all but $`T/k^{10}`$ candidates have at least $k$ steps outside those groups and no group occupied more than $`L/4`$ times. Indeed at one root the probability of at least $k$ steps in a specified group set is bounded by $`2^{2k}(4\epsilon)^k`$. The probability of any group having more than $`L/4`$ hits is $`2^{-\Omega(k\log k)}`$ by the binomial tail and a union over groups. Apply Markov to the fraction of bad candidates for each fixed set. The number of sets is at most $`2^{G H_2(4\epsilon)}`$, with $`H_2`$ the binary entropy. Take $`\epsilon`$ small enough. No independence between different roots or between repeated roots was needed.

Now fix a subspace of dimension at most $`\epsilon d`$ and choose an information set of sites of that size or smaller, so projection is injective on the subspace. Use that set for the heavy groups. At a good candidate, first condition on distinct low hits within each group. If this event is impossible the candidate is never live. Otherwise up to $`L/4`$ sites are sampled uniformly without replacement in each group. In light groups each exposure has probability at least $`2/3`$ of falling outside the information set, since at most $`L/4`$ positions are inside and at least $`3L/4`$ remain. With probability $`1-\exp(-\Omega(k))`$ at least $`k/4`$ hits in light groups fall outside, by domination of a binomial. Reveal the inside sets. If $s$ sites in a light group of outside size $`l'`$ remain to be chosen then the conditional choice is uniform on at least
```math
                        \binom{l'}s\ge 2^s
```
possibilities, since $`l'\ge 3L/4`$ and $`s\le L/4`$. The inside sites determine at most one allowed outside completion. Thus the **unconditional** probability over lows of both a live candidate and a toggle in the subspace is $`\exp(-\Omega(k))`$ at each good candidate, with the highs fixed.

The low draws are independent through $`K=2k^5`$ distinct measured addresses. On injectivity of the earlier map, a union bound on ordered subtuples, equivalently the factorial moment of order $`k^4`$, bounds the chance of at least $`T/k^8`$ such successes by
```math
                  \left(2k^8\exp(-\Omega(k))\right)^{k^4}.
```
This pays even for all $`2^{d^2}`$ possible spanning matrices. With $`M\ge T/100`$ the two exceptional counts together are less than $`M/k^6`$ for large $k$. This proves the test.

**Cost of an exceptional rank.** For fixed $A$ and independent uniform nonsingular $`B'`$, the chance that $`\ker(A+B')`$ has dimension at least $`u=\lceil\epsilon d\rceil`$ is at most
```math
                             O(2^{-u(u-1)/2}).
```
There are at most $`O(2^{u(d-u)})`$ subspaces of dimension $u$ by counting bases. On any one of them equality of the two maps imposes $`ud-u(u+1)/2`$ independent binary constraints on a uniform alternating matrix. This follows by taking the space to the first $u$ coordinates under congruence. Conditioning on nonsingularity costs at most three. This rank estimate times $`2e^{4j}`$ is $`2^{-\Omega(k^4)}`$ if $c$ is small enough.

On the remaining pairs use the subspace test. Since $`\theta^2\le 4j/M`$ we have $`\theta^2|I|\le 4j/k^6=o(1)`$. Thus the bound in (3) is at most $`2\theta^2 |I|+2\mathbf1_{\{i\in I\}}`$. Taking expectations by (4) gives $`O((j+1)2^{-d})`$. These estimates prove a mean absolute covariance bound $`2^{-\Omega(k^2)}`$ for each of the statistics also at the larger order, on the indicated high-probability event. We did not condition the latent vectors on any of the final promise tests.

## Sampling on the same list

Use $`D=2^{40j+24k}`$ independently sampled nonsingular alternating matrices. Each can be drawn by taking at most $`100(40j+24k)`$ independent uniform alternating trials and keeping the first of full rank. Fall back to a fair parity if any cap is hit without success. The union bound on these cap failures is negligible. These coins are independent of the latent data, and conditional on the success of the sampling they give the desired product law. Equivalently one can generate them in any recovered site order, by the invariance noted above.

For each statistic $`H_i`$ including index zero take its empirical mean over the $D$ matrices on this list. On the data fixed above, its variance over the fresh latent values and matrices is bounded by
```math
                     2 e^{4j}/D + 2^{-\Omega(k^2)}.
```
For the single-matrix terms use the crude bound in (3). For every pair of different **draws**, use the mean covariance estimate for independent matrices, including the possibility they happen to coincide. The per-matrix expectations are identical by bounded independence, so varying the matrices adds no other variance term. The test in the previous section only concerns the index lists and leaves this reasoning valid.

By Chebyshev and a union over $`M+1\le 2^{3k}+1`$ statistics, with probability tending to one their errors are simultaneously at most $`\sqrt{j/M}/24`$. Indeed even multiplying the displayed variance by $`O(M^2/j)`$ gives a vanishing bound. These probabilities include the random trial list and the sampled matrices. They imply that on a set of exteriors of probability tending to one, the probability of success over the matrix sampler tends to one, by Markov applied to its conditional failure probability.

Use the following explicit decision. Compute every weight from the signed change table. Check positive total and require on each retained candidate
```math
        \frac{\sum_A W(X(A))X_i(A)}{\sum_A W(X(A))}
                         \le -\frac1{16}\sqrt{j/M} .                     \qquad (5)
```
The sums count sampled repetitions. The sign and squared rational inequality are enough. The preceding simultaneous bounds and (2) imply this check. If it fails, output an independent uniform parity. Otherwise sample by the integer weights, rounding the total **up** to a power of two and falling back to an independent uniform parity on overflow. The retained mass is at least one half. Thus the separation excess on each candidate is at least $`\sqrt{j/M}/64`$ conditional on passing (5), and on a typical exterior at least $`\sqrt{j/T}/128`$ including the sampler failures. The probabilities concern each candidate under one law. A single realized parity need not work on all of them.

For $`j=k`$, choose $`l=2k-a`$. For $`j=\lfloor c k^4\rfloor`$, choose $`l=2k+\lfloor\log_2(k^3)\rfloor-a`$. Taking the fixed integer $a$ sufficiently large in terms of $B$ and the relevant absolute constants gives (1) in either case. The integer logarithm need not use any approximated real logarithm.

The substituted mean is small even after selection. For every nonsingular alternating matrix, on all $`2^{26k}`$ distinct measured addresses, the signs multiplied by the distinct-hit indicator are centered in the initial latent values at fixed index data. Independence through $`2k^5`$, the even moment of order $`2k^4`$ and a union over $`2^{O(k^4)}`$ matrices give simultaneous absolute bound $`O(k^2 2^{-13k})`$ on their uniform address means, with failure $`\exp(-\Omega(k^4))`$. This is the [weighted low estimate](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#revealing-the-low-data) with equal weights. The fair fallback has zero such mean. The same statement holds for **every mixture** of the sampled matrices with their true weights held fixed.

The checks of the exterior, print sizes, full table and physical identities and the rule on decline are as in the [triangle comparison](a-larger-signed-gap-from-three-crossing-sums-on-the-changed-array.md#moving-a-whole-question-through-the-changed-cells). In particular when old sites are correctly identified the erased table is verified by full signed extensions for representative keys. It contains the true change and the correct diagonal weight, or we decline. Check distinctness of the retained keys and $`M\ge T/100`$ on the **candidate list**, as well as the public requirements. For the proof of the probability of distinct keys one can require distinct changes on all measured addresses. Conditional on the nonzero toggle at each point, fix two points with the same toggle. Equality of the changes requires their independent latent vectors to differ by a multiple of that toggle, by the edge formula. A union over pairs costs at most $`2^{52k+1-d}`$. The high promise ensures nonzero toggles. Full rank of the early map, together with the signed recovery checks, now gives distinct table keys.

Consequently a rare failure of an estimate used to prove (5) cannot reverse the actual sign on the correctly read layout. The explicit check either passes on all live candidates or sends a fair parity. In computing the unconditioned comparison, old-name misidentification costs $`2^{-\Omega(k\log k)}`$. For the substituted estimate one may work directly in the actual coordinates for any sampling order, since **all** nonsingular masks are covered, provided the array incidence was recovered. The original signed incidence result applies on this grammar. The probability the actual candidate is live is bounded below by a positive constant. Together these facts give the stated signed comparison including failures.

The number of candidate completions, the preliminary public checks and the work per matrix trial have polynomial caps in the printed size, with fair fallback on malformed calls. The final checks sum contributions from every trial. Each sample needs at most $`O((j+k)d^2)`$ unbiased bits for its matrix. The final weighted draw uses $`O(\log D+j\log T)`$ bits for large sizes, and the weights and sums have that bit length as well. Reserve a further full uniform mask for fallback. The first line of the table at the start pays for the size of $D$ in **both** time and random bits. It is a comparison with the unbounded postprocessing in the storage lower bound. Only the second line has a polynomial cap after the message. The message itself must be obtained separately.

## Signed check and a failed shortcut

The [paired coefficient and physical checks](../experiments/checking_the_alternating_masks_on_partial_old_stores.py) and [joint weighted identities](../lean/TwoWeightedMasksOnTheSameCandidateList.lean) were run from `2998940d5`. Lean 4.19 at trust zero with standard axioms verifies the contraction given the mixed moments and the scalar implication for the signed main term. The subspace and sampling arguments are handwritten. The exact coefficient replay compares 5,832 sums on overlapping sign sets with all possible relative signs on the overlap. On four coordinates the 28 nonsingular alternating matrices give 336 ordered pairs with no nonzero agreement, 420 agreeing on three nonzero inputs and 28 agreeing everywhere.

Use the [same 37 old positions](a-larger-signed-gap-from-three-crossing-sums-on-the-changed-array.md#check-on-the-signed-clauses) on the original 1,236,892-name, 5,118,749-clause reduced signed layout. The preprocessing here uses the odd equations and omits the last $l$ old bits in physical order. We check full completion lists, with multiplicities when the projection is not injective. The test below uses $`j=1`$ and measures before the pointwise decline check so failures are visible.

* Limiting the calculation to the 20,160 invertible four-by-four matrices between two halves, with transpose on the other side and zeros on both diagonal blocks, loses a candidate. At three omitted bits, the average real-minus-substituted separation is $`161721/1048576`$, yet the minimum real separation is $`3997/16384`$. Invertibility alone is insufficient on the realized list.
* A fixed sample on **all** edges, accepting 8,192 nonsingular matrices in 19,604 trials, has 8,164 distinct sign profiles. For two through five omitted bits all 32 genuine settings beat one half and their matched substitutions. At five omitted bits the list has sixteen distinct measured addresses. The smallest real separation is $`152479/262144`$, the minimum signed separation gain is $`157717/4194304`$ and the average gain is $`47967/1048576`$.
* At six omitted bits there are all 32 addresses. Every true probability still exceeds one half. Fifteen exceed the matched value, the smallest difference is $`-4011/262144`$, and the average difference is **zero**. This small control does not satisfy the growing uniform-address estimate. It demonstrates why checking the absolute value against one half alone cannot certify the comparison.

The sample seed makes the arithmetic reproducible. In the argument the fair sampler uses the explicit independent caps above. The test rechecks the old word under each of the 32 sign changes and the complete original physical pair. It uses the erased table projected from the actual signed clauses. It supplies no efficient way to obtain the old prefix on every input.

```sh
python3.13 -B experiments/checking_the_alternating_masks_on_partial_old_stores.py --signed
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/TwoWeightedMasksOnTheSameCandidateList.lean")
```
