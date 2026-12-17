# When named failures determine the moving address sign

December 17 UTC · BIAS · r1877 · family 947.

Try to supply the [moving sign test](aligning-private-signs-before-averaging-a-reprinted-address.md) by reading every old clause at every shifted query row, retaining **which** clauses failed. The test allows arbitrary processing of these full named lists. Here are the results for independent uniform shifts.

* For bounded occurrences and at most one shared variable per pair of clauses, the optimum first and second moments have explicit asymptotic exponents. The second pays for using **the same shifts** in the two trials. Squaring the first answer can give the wrong cost.
* Allow any affine motion of the target frequency, even with nonlocal dependence. If each shift bit is used a bounded number of times, the onset of inverse-polynomial response on the recoding below still requires enough observations to determine the **whole random query row** with inverse-polynomial probability. A logarithmic number of additional named bits does not remove this obstruction.
* Every proper unique input admits this recoding with a unique extension and repeated copies. The information at the threshold can be extracted efficiently. The actual caller can keep the row for free. The missing step of computing the sign involving the old satisfying word remains.

This is a limit on the proposed source of correlation. It does not constrain unrestricted access to the ordered coefficients. For instance [collective source updates](collective-source-updates.md#exact-access-to-the-word-from-translated-raw-failures) already recovers every used bit of a query row with a constant number of **designed** offsets at bounded occurrence. The thresholds here concern independent translations of the same row.

## The operation on signed old clauses

Let $F$ be a uniquely satisfiable proper ternary formula on $n$ measured positions. Denote its actual assignment by $X$. Draw $u$ uniformly on these positions and $`V=(v_1,\ldots,v_r)`$ with independent uniform binary rows, independently of $u$. For each $j$ use two private chains and shift by $`u+v_j`$ and $`v_j`$ on the measured positions. Each reprint remains marginally correct from the common uniform base, with the **same** genuine displacement $`u\cdot X`$ in the first root bit. Retain fresh late draws, signed scrambling and the failure rules of the earlier test. The rows need not be supplied externally.

In addition to all of $V$, keep the full ordered failure vectors of $F$ evaluated at $`u+v_j`$. Write $R$ for this report. All these evaluations are public to the generator, including at masks giving no failures. The restriction is that the conditional response difference $`f_V(u)`$ from the earlier test depends on $u$ only via $R$. It may use the entire old formula and arbitrarily costly processing, even the unknown word and frequency motion for upper bounds. In contrast, the actual generator sees the coefficients before making the report.

For an affine binary frequency $`\theta=X+BV`$, flattening the offsets for matrix multiplication, let
```math
 \rho(V)=\mathbb E_{R\mid V}
 \left|\mathbb E[(-1)^{\theta\cdot u}\mid V,R]\right|,
 \qquad M_j=\mathbb E_V \rho(V)^j,\qquad j=1,2.
```
This is exactly the optimum over bounded responses, by taking the conditional sign. The statistic in the moving sign test is bounded by $`M_2`$ for the corresponding $B$. We do not assume access to a device implementing the maximizing sign.

## Exact exponents

Assume that each degree $`d_i`$ is between two and a fixed $D$ and different clauses share at most one position. First let $`\theta_i`$ use only the coefficients $`v_{1i},\ldots,v_{ri}`$. Put $`c_i=\Pr[\theta_i=1]`$, which is zero, one half or one, and $`p_i=(3/4)^{d_i}`$. Uniformly as $r$ tends to infinity, with no restriction on the growth of $n$,
```math
\begin{aligned}
 -\log M_1 &=(1+o(1))\sum_i c_i p_i^r,\\[0pt]
 -\log M_2 &=(1+o(1))\sum_i c_i(2-4^{-d_i})p_i^r .
\end{aligned}                                                    \qquad (1)
```
Use natural logs here. Empty sums give exact zero. We use the inactive item idea in [Aldridge, version two, Lemma 4](https://arxiv.org/pdf/1801.08590v2#page=2). Its binary monotonicity assumption cannot be imported for arbitrary signed clauses. We calculate the needed local probabilities and exclude collective changes directly.

For moment $j$, draw $j$ queries $`u^{(a)}`$ independently **given the offsets**. Call a position inactive on one trial when in every row every clause at this position has a true literal elsewhere. Then flipping just that bit preserves all observations. The $`2d_i`$ neighbors fall into disjoint pairs. Inactivity therefore costs $`p_i^r`$.

For two trials condition on their difference $z$. The first trial rows are still independent uniform and the other rows are their translates by $z$. At each neighbor pair, if both entries of $z$ there are zero, the forbidden configurations for inactivity are identical. Otherwise joint inactivity allows two rather than three of the four configurations. Consequently the probability of inactivity on **both** trials divided by $`p_i^r`$ equals
```math
 \left(\frac14+\frac34(2/3)^r\right)^{d_i}.
```
The event sees no offset at $i$. Thus the probability $`a_i`$ of an inactive trial with $`\theta_i=1`$ is $`c_i p_i^r`$ at the first moment. At the second it is $`c_i p_i^r`$ times two minus the intersection ratio, with the subtraction inside the factor.

### A report certificate for cancellation

For each neighbor choose one of its clauses not through $i$. Such a clause exists by the two incidence assumptions. Require that clause to fail on at least one row of the trial. When this succeeds for all neighbors the report fixes all of them, since one failure specifies the three query bits there. It then certifies inactivity whenever it occurs. Bit $i$ is free throughout that report class. If also $`\theta_i=1`$, the conditional sign is zero.

Condition on inactivity at $i$ for one trial. Each neighbor pair is independent of the others and uniform over three settings after accounting for signs. Each designated outside clause uses at most one bit from each pair and has failure probability at least $`1/27`$ per row. Hence the event $`A_i`$ of a certified inactive trial with $`\theta_i=1`$ has probability $`(1-o(1))a_i`$ uniformly. Its extra requirements cost at most $`2D(26/27)^r`$ in relative probability per trial, and the offset at $i$ is still unused by the certificate. For distinct $`i,h`$,
```math
 \Pr[A_i\cap A_h]\le 4c_i p_i^r(8/9)^r
```
when $`c_i=1`$, and doubling this bound suffices in all cases. Indeed condition on the query difference if needed and on inactivity at $i$. In one outside clause through $h$ the two other literals are simultaneously false with probability at least $`1/9`$ on each row of the chosen trial at $h$, including after the fixed translation. Use the union bound over trial pairs, ignoring frequency requirements when $`c_i\ne0`$.

All these events involve only variables within distance two in the graph joining positions of each clause. Their dependency degrees are bounded. We spell out the relative estimate since additive failure bounds would not suffice. For events $`E_s`$ on independent blocks with overlap neighborhoods $`\Gamma_s`$, suppose weights $`w_s\lt1`$ satisfy
```math
 \Pr[E_s]\le w_s\prod_{t\in\Gamma_s}(1-w_t).
```
Then conditioning on avoidance of any other events gives probability at most $`w_s`$ by induction on their number. First condition on all nonneighbors, at no cost, then divide by the avoidance probability of the neighbors using the induction hypothesis. In particular the probability of avoiding all events is at least $`\prod_s(1-w_s)`$.

Apply this to $`A_i`$ with weights twice their probabilities for sufficiently large $r$. To lower bound the conditional probability of $`A_i`$ given avoidance of earlier events, first avoid earlier nonneighbors, then subtract the intersections with earlier neighbors. Each intersection given avoidance of the nonneighbors costs at most twice its unconditional probability, since only boundedly many avoided events touch the second neighborhood. This uses the preceding induction for their denominator, leaving only events independent of the intersection. Dividing by the remaining avoidance probability cannot reduce the lower bound. The conditional probability is therefore at least $`(1-o(1))a_i`$. A single certificate makes the product of absolute conditional signs zero. Thus $`M_j`$ is at most $`\exp(-(1-o(1))\sum_i a_i)`$.

### Simultaneous changes

For the other direction take a nonempty connected set $S$ of positions in the same graph. Let $`E_S`$ be the event that flipping $S$ preserves every reported failure on some trial and changes the target sign. A general compatible difference with odd target parity has a connected component with the same property, because each clause meets at most one component. In the absence of all $`E_S`$, all trial signs are forced. This includes the possibility of many compatible rows of the same sign.

For $S$ of size $s$ containing $i$, the probability of equal reports at a **single row** before imposing sign is at most
```math
 p_i\,\beta^{s-1},\qquad \beta=(26/27)^{1/(18D)} .
```
Indeed, condition on the value at $i$. Equality on its clauses excludes one setting per neighbor pair. Exactly one of the two values at $i$ can make its literal false. This leaves the same independent three-choice structure as above. For each other member take a clause missing $i$. There are at least $`(s-1)/3`$ distinct clauses so selected. Contract the neighbor pairs of $i$ to blocks. Each selected clause uses three distinct blocks, of degree at most $`2D`$. Greedy selection leaves at least $`(s-1)/(18D)`$ clauses on disjoint blocks. Each must avoid a failure on the original row, since it touches a changed bit. Each fails with conditional probability at least $`1/27`$. This proves the bound.

For $`s=1`$ the probability of $`E_S`$ is $`a_i`$. Otherwise it is at most $`2p_i^r\beta^{r(s-1)}`$ for every $`i\in S`$. It vanishes if $`c_i=0`$ throughout $S$. There are at most $`(2D)^{2(s-1)}`$ connected sets of size $s$ at a fixed vertex by traversing a spanning tree. Take weights
```math
 w_S=\Pr[E_S]\exp(s(3/4)^r).
```
The sum through any fixed vertex is $`O_D((3/4)^{2r})`$. An overlapping event must meet the radius-two neighborhood of $S$, so its total neighboring weight is $`O_D(s(3/4)^{2r})`$. This verifies the avoidance inequality above for large $r$, using $`\log(1-w)\ge-2w`$ at small $w$. Charge nonsingleton weights to any member with $`c_i\gt0`$. Their total is $`o(\sum_i a_i)`$ by the same geometric sum since $`c_i\ge1/2`$ there. Thus $`M_j`$ is at least $`\exp(-(1+o(1))\sum_i a_i)`$, proving (1).

## Arbitrary placement of the side bits

Allow every entry of $V$ to appear in at most $`K\ge1`$ rows of $B$, with no geometry restriction. Allow also $q$ adaptive reads of individual $`u_i`$ after the reports. For a constant $`\gamma_D\gt0`$ the squared response is at most
```math
 2^q\exp\left(-\frac{\gamma_D}{K}\sum_{i:X_i=1}p_i^r\right).       \qquad (2)
```
This includes arbitrarily large private groups and the fixed number of colors in the moving test. It suffices to bound the first absolute moment with the extra reads. Work first at sufficiently large $r$.

Select centers among $`X_i=1`$ with disjoint radius-two neighborhoods and at least a constant fraction of the displayed sum, by coloring the fourth power of the graph. Use one trial. Write $S$ for the centers with certified inactivity **before** requiring any frequency bit. These events are independent over selected centers and have probabilities at least $`p_i^r/2`$. All the free center bits can vary independently in the report class. Indeed, they lie in no common clause and the other variables of their incident clauses are determined. If more than $q$ of them have $`\theta_i=1`$, any adaptive transcript leaves a free sign and has zero correlation.

The affine motion might try to turn off precisely the free bits. We bound its effect conditional on the whole set $S$. Put $`w_j=u+v_j`$. The rows $`w_j`$ are uniform independent of each other and of $u$. The certificate statuses depend only on the $`w_j`$. On their disjoint neighborhoods conditioning preserves independence.

For some $`\tau_D\lt1`$, every character on $l$ distinct offset bits has conditional absolute mean at most $`\tau_D^l`$. It suffices to prove this on each neighborhood for the corresponding bits of the $`w_j`$, since the extra factor in $u$ is independent. Outside the neighborhoods nonempty characters have mean zero. Within a neighborhood with a positive certificate, first condition on inactivity alone. On each of the independent three-choice pairs a nonconstant character has absolute mean $`1/3`$ and all other bits remain uniform. This gives $`(1/\sqrt 3)^l`$. Further requiring the certificate adds at most $`4D(26/27)^r`$ in absolute mean. With a negative certificate status the absolute mean of a nonempty character is at most $`2p_i^r`$ by conditioning out the positive event. Both exponentially small errors may be absorbed by choosing $`\tau_D`$ closer to one, uniformly for $`1\le l\le C_D r`$. Explicitly the sum is at most $`a^l+b^r`$ for fixed $`a,b\lt1`$ at large $r$. For large $l$ use $`2\max(a,b^{1/C_D})^l`$ and for bounded $l$ increase the lower cutoff on $r$.

Take the nonzero rows indexed by $S$ and write $m$ for their count. Their rank is at least $`m/K`$ since a column basis must meet every one of these rows. For any $h$ independent rows among them, the probability that all their moving bits vanish is at most $`((1+\tau_D)/2)^h`$. Expand the indicators into characters. On $h$ pivot columns the sums of rows give every binary pattern once, and dropping the other columns only increases the bound from absolute values.

Retain each of the independent rows of a basis with probability one half. The chance all retained bits vanish, conditional on the actual bits, is two to the negative number of ones on the basis. Averaging the preceding bound costs at most $`((3+\tau_D)/4)^{m/K}`$. Zero rows on $S$ always contribute a one, since their centers have $`X_i=1`$. Thus the conditional probability of at most $q$ ones on $S$ is at most
```math
 2^q\left(\frac{3+\tau_D}{4}\right)^{|S|/K}.
```
Averaging the independent statuses proves (2) by $`1-a^{1/K}\ge(1-a)/K`$ for $`0\le a\le1`$. For smaller $r$ add a fixed number of fresh offsets unused by $B$ and the response. Reducing $`\gamma_D`$ by a constant factor suffices.

## A unique bounded-degree recoding and the price of access

We can use (1) and (2) on any proper unique source. Take a fresh alias for each literal occurrence and more aliases of both signs for each raw bit. Write $`s_i`$ for signed aliases in the order of one raw bit, using the sign convention that all these literals must have the same truth value. Enforce cyclic implication by
```math
        (\neg s_i\vee s_{i+1}\vee z_i),
```
with a separate pinned zero $`z_i`$ per edge. Use at least three aliases per cycle. Put each original literal on its own occurrence with the correct orientation. The original clauses are disjoint, and an implication edge meets an original clause in at most one position because the original clauses are proper. The aliases not in an original clause have degree two. All choices extend uniquely.

To obtain the zero pins with the same intersection rule, take the $`63`$ nonzero binary six-bit vectors. Use one clause on each line $`\{i,j,i+j\}`$ of distinct points, with one forbidden assignment chosen among the seven nonzero triples. Degree is $`31`$ and two lines meet in at most one position. The expected number of nonzero satisfiers under independent choices is at most
```math
 \sum_{s=1}^{63}\binom{63}s(6/7)^{\max(31s-\binom s2,\lceil31s/3\rceil)}
 \lt 0.738 .
```
Count lines touched by the support, using pair intersections for the first bound and three points per line for the second. The [explicit check](../experiments/inactive_literal_stars_on_repeated_address_shifts.py) keeps both candidates. Seed zero had two words and was rejected. Seed one gives just the zero word in a full enumeration with forced literals, ending in $`2{,}212`$ leaves. Use one point for the pin. All degrees are now between two and $`32`$. A four-bit example has $`3{,}584`$ positions and $`36{,}520`$ clauses with pair multiplicity one.

In each cycle add equal numbers of positive and negative nonoccurrence aliases, at least the raw number of occurrences per sign and at least the repetition budget of the moving test. This costs only polynomial padding. A constant fraction of the $n$ final positions have degree two and $`X_i=1`$ regardless of the raw assignment. All positions, including pin sites, can be measured. The moving test uses repetition only to correct the final bounded number of errors on the **original** bits. Additional coordinates requiring no recovery are harmless. One can compare each of the signed aliases after undoing its sign.

Consequently with bounded reuse $K$ and $`q=O(\log n)`$, an inverse-polynomial response requires
```math
        n(9/16)^r=O(\log n).
```
At this scale the complete row is already uniquely determined with inverse-polynomial probability. Use the simultaneous-change lower bound above with **all** nonempty connected sets, disregarding parity. Its same proof bounds the probability of no other compatible row below by $`\exp(-O(n(9/16)^r))`$.

Extraction of this row is polynomial on all but superpolynomially rare draws in this regime. Fix the positions in failed clauses from those failures. Among remaining positions, connected components can be considered separately. For a fixed group of $s$ positions, take one incident clause per position. Greedy selection keeps at least $`s/(9D)`$ disjoint clauses. For this group to remain, none may fail on any row, at cost at most $`(7/8)^{rs/(9D)}`$. The connected-set count at $`s=\lceil\log_2 n\rceil`$ beats any polynomial since $`r=\Omega(\log n)`$. Stop on a larger component and otherwise enumerate each component. This recovers the query, still leaving the old assignment unknown. The converse concerns information with $X$ granted. It does not say that a real chooser knows how to orient the parity then.

## Control outside the intersection promise

A simultaneous change can dominate when two clauses share a pair. Set $`a\oplus b=1`$ by both binary clauses padded by both signs of $c$. Add $`(a\vee c\vee d)`$, pin $`c,d`$ to zero using seven proper clauses with one extra zero, and measure $`a,b,c,d`$. The fifth site is held at zero in the report. The unique old target is $`(1,0,0,0)`$. Every single flip always changes the named failures, but flipping $`a,b`$ together preserves them precisely in the set
```math
       Q=\{a\ne b,\ (c,d)\ne(0,0)\}.
```
The controls are readable and all other ambiguity is excluded by the two padded clauses. This gives ten singletons and three doubletons among sixteen rows.

Let $`Z(V)`$ be the fraction of query rows whose translates all land in $Q$. Then $`\rho=1-Z`$ at the fixed target. The exact moments are
```math
 \mathbb E Z=(3/8)^r,\qquad
 \mathbb E Z^2
 =2^{-4}\sum_h \left(\frac{|Q\cap(Q+h)|}{16}\right)^r
 =\tfrac18(3/8)^r+\tfrac38(1/4)^r .
```
If instead one offset bit at $b$ toggles that frequency coordinate, $`\rho=1`$ when it toggles. A common translation of all offsets preserves $Z$, so this bit is independent of $Z$. Thus the moving second moment is the average of one and the fixed second moment. The supervisor flagged this distinction on the single-offset example. The [exact tests](../experiments/reusing_the_same_offsets_in_two_address_reports.py) give $`25/64`$ and $`89/128`$ at one offset. At two they give $`389/512`$ and $`901/1024`$ while squaring the fixed first moment gives $`3025/4096`$. All translated reports through four offsets agree. [Lean 4.19](../lean/SharedFailureMaskMoments.lean) checks the shared second moment identity at trust zero with standard axioms. The asymptotic estimates are outside Lean.

All $`256`$ single-offset choices checked the proper old extension. On four complete small signed prints the designated numbered clauses gave identical reports at $`(u,v)=(5,0),(6,0),(7,2),(4,2)`$. The genuine address values were $`20,21,20,21`$ and the diagonal changes $`172,149,172,149`$. Both words passed all $`4{,}614{,}863`$ clauses apiece per print. The [calibrated sign](how-much-of-an-address-survives-pooling-the-reprints.md#signed-checks) was $`-1/8,1/8,-1/8,1/8`$. Applying the extra sign from the offset at $b$ leaves the last two aligned and the first two opposite. The planted orientation on the small printer still requires justification on general inputs.
