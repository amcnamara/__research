# Sharing a random seed across each registered SAT pivot

On the registered signed socket reduction, suppose each exterior site reads one independent seed at every pivot incident to it, plus private randomness, and emits a fair bit. The rule at each site may depend on the complete signed input. On **every nonfallback layout** the expected optimized loss is at least **$`2.8169963631P`$**, where $P$ is the number of pivots. If each site additionally reads the independent exterior seeds at itself and its pair-neighbors, the bound is **$`2.8141388617P`$**. Both exceed the strict cutoff $45P/16=2.8125P$. Either orientation of the same sampled exterior can be tried with optimal pivots, either anchor and arbitrary private bits. Its chance of passage is exponentially small at fixed registered degree. On the actual fallback, a fair rule using only pivot seeds attains zero on every draw. [Source reduction](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) · [Previous exterior-neighbor bound](fair-radius-one-exterior-rules-on-the-registered-sat-rows.md) · [Pointwise native loss](lean-pointwise-loss-for-both-five-row-printers.md)

## Decoupling one shared source

Write $S(p)$ for the sixty exterior sites of pivot $p$, $N$ for the number of exterior sites, and $`D=3{,}571{,}320`$ for their common degree. There are thirty rows per pivot and $DN=60P$. The signed compiler's repair and component joins leave no pivot–exterior incidence cycles of length four or six on a nonfallback output, including at the smallest allowed replication. In particular, two different pivots share at most one site. Each site carries an independent seed $`U_v`$. In the pure pivot model it reads only its own $`U_v`$. In the combined model it can also read the $`U`$'s at its exterior pair-neighbors. Each pivot carries an independent $`Z_p`$, independent of all $`U`$'s. Its distribution and dimension may vary with $p$. [Registered girth calculation](fair-radius-one-exterior-rules-on-the-registered-sat-rows.md#which-neighborhoods-the-compiler-separates)

Condition on all $`U`$'s. For the output bit $`X_v`$, let $`m_v=\mathbb E[X_v\mid U]`$ and $`d_{vp}=\mathbb E[X_v\mid U,Z_p]-m_v`$ for incident $p$. As functions of their distinct independent pivot seeds, the $`d_{vp}`$'s have conditional mean zero and are mutually orthogonal. Their inner products with $`X_v-m_v`$ are their own squared norms, by conditional expectation. Consequently
```math
 \sum_{p:v\in S(p)} \mathbb E[d_{vp}^2\mid U]\le m_v(1-m_v).
 \qquad (1)
```
Fix $p$. Every other pivot seed available to any of its sixty sites occurs at most once among them. Conditional on $`U,Z_p`$, the sixty output bits are therefore independent. Compare with a second experiment that gives each incidence $vp$ its own independent copy of $`Z_p`$. Conditional on $U$, the second experiment gives independent Bernoulli bits of probabilities $`m_v`$.

In literal-false coordinates the loss $F$ at a pivot is the minimum of its two critical row counts. A critical row has both exterior literals false. $F$ is nondecreasing in each of the sixty coordinates, and every single-coordinate change increases it by zero or one. Thus every two-coordinate mixed difference belongs to $`\{-1,0,1\}`$. This includes the two coordinates of one row. The multilinear extension $G$, obtained by independent Bernoulli draws, inherits the absolute bound one on every mixed partial everywhere on the unit cube. Signed variable coordinates just change derivative signs. If $b$ is the vector of the conditional means and $d$ the shifts at $p$ in the same coordinates, Taylor's formula on the segment $b+td$ gives
```math
 \left|G(b+d)-G(b)-\nabla G(b)\cdot d\right|
 \le\sum_{i\lt j}|d_i d_j|
 \le \frac{59}{2}\sum_i d_i^2 .
```
The linear term averages to zero given $U$. Summing this comparison over all pivots and applying (1) proves
```math
   |\mathbb EL-\mathbb EL_{\rm split}|\le\frac{59}{2}H,\qquad
   H=\sum_v\mathbb E[m_v(1-m_v)]\le N/4.
 \qquad (2)
```
The same comparison holds separately for the complemented exterior. It estimates the actual optimized nonlinear score. Estimates for covariance matrices in independent-source networks concern second moments, and the earlier compact-print result generates fair pivots and then optimizes the exteriors. Here the shared sources generate the exteriors. [Network covariance decomposition](https://arxiv.org/abs/2103.14840) · [Fair pivots on the compact print](fair-pivots-from-shared-random-and-quantum-sources-on-the-compact-sat-image.md)

## How much variance remains for the pair neighbors

For independent fair exterior bits the mean per pivot is
$`\mu=\mathbb E\min(\mathop{\mathrm{Bin}}\nolimits(15,1/4),\mathop{\mathrm{Bin}}\nolimits'(15,1/4)) =405989817103029675/2^{57}`$, with independent binomials. The split model in the pure case has this law. Equation (2) gives
```math
 \mathbb EL/P\ge \mu-885/(2D).
 \qquad (3)
```
This exceeds $45/16$ from integer degree 95,774 onward on the stipulated regular linear incidence geometry.

In the combined model put $`h_v(U)=2m_v-1`$. These functions are centered, and their total squared norm is $N-4H$. In the split model the spin covariance on a pair edge $uv$ is precisely $`\mathbb E h_u h_v`$. The exterior graph is simple and triangle-free. Its adjacent closed neighborhoods have just their two endpoint seeds in common. The earlier orthogonal projection estimate, scaled by the actual total squared norm, gives
```math
   \sum_{uv\in E}|\mathbb E h_u h_v|\le \tfrac12\sqrt D\,(N-4H).
```
The signed incidence girth also separates the exterior seed sets for different rows of a pivot. Split critical-row indicators are thus independent within each bank and across banks there. In the fair case each rate is at least $`(1-|\mathbb E h_u h_v|)/4`$. Independently erasing that row with probability $`|\mathbb E h_u h_v|`$ and using the fair rate $1/4$ on survival can only lower the optimized mean. The fifteen-row erasure bound charges at most $`\mu/15`$ per expected erasure. [Projection calculation on heterogeneous functions](fair-radius-one-exterior-rules-on-the-registered-sat-rows.md#the-correlation-budget-on-the-actual-signed-graph) · [Bank erasure bound](how-many-fair-exterior-pairs-can-help-on-the-registered-sat-lift.md)

With $`\theta=4H/N`$, the resulting loss bound for the joint model is
```math
 \mathbb EL/P\ge
 \mu-\frac{2\mu}{\sqrt D}(1-\theta)-\frac{885}{2D}\theta
 \ \ge\ \mu-\max\{2\mu/\sqrt D,\ 885/(2D)\}.
 \qquad (4)
```
At the registered degree the first term wins. The extra shared pivot seeds use precisely the variance budget to which the pair-only savings were charged. This explains why the earlier numerical floor still holds. Equations (3) and (4) bound both orientations even when their actual optimized means differ.

The previous small-bias tolerance also carries over. For raw spin means $`a_v`$, set $`b_1=N^{-1}\sum|a_v|`$ and $`b_2=N^{-1}\sum a_v^2`$. The centered split functions now have total variance $`N(1-b_2)-4H`$. Exact sign balance bounds the mean positive linear term in the erasure deficit by $`b_1`$, and the mean absolute product of two site biases by $`b_2`$. The same calculation gives
```math
 \mathbb EL/P\ge
 \mu[1-2(b_1+b_2)]-(1-b_2)\max\{2\mu/\sqrt D,\ 885/(2D)\}.
```
In particular both means are greater than $2.8125286P$ if every $`|a_v|\le1/3500`$. [Signed-bias calculation](fair-radius-one-exterior-rules-on-the-registered-sat-rows.md#turning-an-edge-budget-into-optimized-loss)

## Tails, packing and the compiler fallback

A single pivot seed can influence costs at its own pivot and the other $D-1$ pivots at each of its sixty sites. Set $`K_p=1+60(D-1)`$. In the pure case each private site seed reaches at most $D$ costs. In the joint case one exterior seed can reach at most $D^2$ costs. Use $`K=K_p`$ or $`K=\max(K_p,D^2)`$, respectively. If the excess of the corresponding lower bound over $45/16$ is $`\delta>0`$, read-$`K`$ Hölder and the bounded exponential moment for a cost in $`[0,15]`$ give
```math
   \Pr[\text{either orientation passes}]\le
   2\exp[-2\delta^2 P/(225K)].
```
The exponents per pivot exceed $`8.38\cdot10^{-16}`$ and $`1.87\cdot10^{-21}`$, respectively. Informed changes of $a$ exterior sites can save at most $Da$ failures, so replace $`\delta`$ by $`\delta-60a/N`$ when positive. Polynomial retries are covered if the new source law qualifies conditional on the choice of rule and past trials. The proof grants arbitrary optimal pivot and microscopic completion after every draw. A deterministic algorithm that globally fixes the seeds can have a different success guarantee. Read-$`k`$ [concentration](https://arxiv.org/abs/1205.1478) · [Direct sum of optimized physical costs at either anchor](lean-pointwise-loss-for-both-five-row-printers.md)

The order $1/D$ of the greatest possible pure-model saving over the independent mean holds uniformly on regular linear layouts. Greedily pack pivots with disjoint sixty-site sets, marking at least $`P/K_p`$ pivots. At each marked pivot set the two literals of every exterior row to opposite truths, using one fair pivot seed to flip all those choices together. Every other site draws a private fair bit. Each unmarked pivot meets each marked one in at most one site. Its sixty bits are independent, so its mean is exactly $`\mu`$. The loss is zero on the marked pivots in either orientation. The guarantee is a mean saving of at least $`\mu/K_p`$ per pivot. Equation (3) gives the upper bound $885/(2D)$. The construction uses the signed input and the greedy incidence packing.

The fallback puts rows between two shores of size $`n=30\lceil D/30\rceil`$. Consecutive groups of thirty heads on the right form a fixed block $B$ for all offsets $t$. Every right site in $B$ reads the seed of the pivot at offset zero for $B$. Output that common fair bit across the block, and let the left sites be privately fair. At a given offset, the right negation at head $j$ is $`(j+t)\bmod 2`$ and the pivot negation is $`1\oplus(j\bmod2)`$. Their XOR is constant over the thirty rows. One of the two banks therefore has a true right literal in every row, making its cost zero. Either orientation admits perfect physical completion at every draw. Many different pivots meet the same thirty right sites, exactly where the conditional product in (2) would fail. Splitting all pivot seeds on this fallback gives ordinary independent fair bits.

The receiving procedure finds the two shores of the pair graph, groups a candidate shore by identical incident pivot lists, and chooses a common pivot per thirty-site group. It reads relative signs there and checks at every pivot that the source and the corrected right-literal sign XOR pivot negation are constant across its rows. Successful checks certify the zero answer even after signed site gauges and renumbering. Earlier signed comparisons and the ordinary odd-row solver already recover perfect deterministic words on the tested fallback. [Received signed comparisons](a-signed-pivot-comparison-on-growing-bipartite-exterior-components.md)

## Finite checks at the original verifier

The checker tests all 2,036 relevant mixed differences of the literal cost and all 512 conditional projections for two nonuniform pivot seeds and a private bit. It also evaluates 2,097,152 eight-site, seventeen-seed cases directly before comparing their exact means with the conditional independent-row calculation. A degree-two signed socket has 120 pivots and cutoff 337.5. The true and split means below are per full instance. A second set of fair nonlinear tables uses the actual adjacent exterior seeds in addition to both pivot seeds at every site.

| Socket rule | First mean | Complement mean | Split mean for each orientation |
| --- | ---: | ---: | ---: |
| Pure pivot seeds and private bits | 337.532288 | 337.532288 | 338.054432 |
| Pivot and neighboring exterior seeds | 337.478142 | 337.345646 | 337.502633 |
| Sixty disjoint shared pivots | 169.027216 | 169.027216 | 338.054432 |

On the actual 68,400 bare and 90,000 decorated clauses, the first joint draw and its complement lost 332 and 344. The older one-bank matcher and the full signed-fork reader both gave zero on those same files. On a separately gauged degree-sixty fallback of the same two file sizes, eight fair draws and their complements all scored zero. The constant exteriors there cost 317 and 338, and the old signed-fork reader already returned zero. Flipping both exterior occurrence signs on a single selected fallback row rejected the proposed common-source phase test. The degree-3,571,320 bounds follow from the literal compiler and rational arithmetic. The materialized full files are the scaled controls. A BQP or deterministic formula-only passing-word constructor for every satisfiable output remains open. [Exact finite checks and full-word replay](../experiments/check_sources_shared_by_all_sites_of_a_signed_sat_pivot.py)
