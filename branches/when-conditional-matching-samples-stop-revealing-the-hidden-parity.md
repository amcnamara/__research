# When conditional matching samples stop revealing the hidden parity

A change to the right multiplicities removes the linear-sample shortcut in [the hidden parity construction](learning-one-long-parity-at-a-colored-matching-boundary.md). Give every **nonzero** live boundary word $W=2^b$ additional completions. The left test accepts only zero, so all these new words disappear at the join. The two marker profiles remain $`1:2`$ and $`1:0`$.

Let $`m\ge3`$ be the number of data bits and $r$ the maximum rank of the affine pins. Put $`M=2^{m-r}`$. The following worst-case bounds are for deciding the sign with error at most $1/3$ or returning the two original names to total variation $1/4$. Readers can be adaptive. The sample interface is classical even if the counts are coherent.

| Access when $`M\ge2`$ | Calls up to absolute constants |
|---|---|
| Conditional samples alone | $`\min(WM,W^2\log M)`$ |
| Exact linear counts alone, randomized classical | $M$ |
| Exact linear counts alone, coherent | $`\sqrt M`$ |

For example when $b=m$, samples alone cost order $`2^{2m-r}`$, and a sufficiently small constant times that many does not reduce either count bound by more than a constant factor. At $r=m$ a single sample or count at the live zero suffices. One known numbered link gives the sign in the written input at every rank. All the costs above concern restricted boundary access.

**Mixed access.** Write $p=1$ for classical counts and $p=2$ for coherent counts. With at most $q$ counts and $s$ samples, if $`(q+1)^p\le2^{-52}M`$ then necessarily
```math
 s=\Omega\left(\min\left\{WM,\ W^2\log\frac{M}{(q+1)^p}\right\}\right).
```
Conversely for each integer $`1\le K\le M`$ there is an algorithm using
```math
 O\left(\min\{WM,\ W^2\log(512M/K)\}\right)
 \quad\text{samples and}\quad O(K^{1/p})\quad\text{counts}.
```
For $K=1$ it uses no counts. The filtered algorithm charges a classical transform on an explicit list of length $M$. Its sample cost alone does not establish a polynomial running time in the written length.

## Realization on the same cut

Grant [the private-color and crossing construction](learning-one-long-parity-at-a-colored-matching-boundary.md#realizing-the-words-and-labels), f705e0a0. Keep the same data, guard $g$, left side, hidden sign $d$, and hidden binary support $a$ in the set $A$ of words of weight at least $`\lceil m/2\rceil`$. The left has one word with guard zero and two with guard one, all with data zero. The right has one default with guard zero and data zero. For guard one its multiplicity at $x$ is
```math
 w_{a,d}(x)= W[x\ne0]+[a\cdot x=d].
```
All dot products are binary. Thus the total live count is $`W(2^m-1)+2^{m-1}`$. The two signs and all supports have the same public cut labels, defaults, total, templates, sizes, left side and marginal counts on fewer than $`\lceil m/2\rceil`$ data bits even given either guard. Indeed the common term is explicit and a free bit still participates in the old parity. The private interior and its occurrence lists are withheld.

Here are the changes before the two splits. In a positive exact-one row $E$ place the default true name first. Write $F$ for forced false. In the $5m-1$ original rows, retain all $m-1$ XOR gates but give the last output complement its own new name $`\bar P`$. Then $`P=a\cdot x`$. Add
```math
 E(\bar z,z,F),\quad E(\bar g,z,y),\quad E(\bar P,P,F),
 \qquad
 \begin{cases}
 E(\bar z,P,t)&d=0,\\[0pt]
 E(\bar P,y,t)&d=1.
 \end{cases}
```
The choices $y=1$ and $z=1$ are the two live arms. With $y=1$ the last row requires $P=d$. With $z=1$ either parity is possible. With guard zero both arms are off, $x=0$ and $P=0$. All unused helpers are uniquely determined.

Compute the complement of the OR of all data bits. For each two-input step on $u,v$ use fresh helpers and outputs
```math
 E(\bar u,j,k),\quad E(\bar v,k,l),\quad E(h,j,l),\quad E(\bar o,j,v).
```
The first three rows give $j=u(1-v)$, $k=uv$ and $l=(1-u)v$ uniquely. The fourth gives $`o=u\lor v`$. Its complement is all the next step needs. At the end add $`E(\bar o,z,t')`$ and $b$ rows $`E(\bar z,e_i,f_i)`$ with separate pairs. The latter contribute exactly $2^b$ choices on the new arm. The former forbids that arm at zero.

The right list now has $9m+b$ rows. The only repeat inside any row is still the two false slots in the original constant row. Duplicating the list before splitting keeps even the singleton occurrences separated across rows. In the second split all exposed slots $9i+1$ for $`0\le i\le m`$ and their two local tags stay in the old positions. The successor on each of them leads to a row of the second class determined by that local indicator. The proof for the omitted odd checks and the labelled cut is unchanged. Every new row attaches to the data, guard, constant or a helper already attached. The three-cycle links surviving the omissions keep both sides connected, and the switched contacts enforce equality on exactly those bits. The number of labelled edges before the last split is
```math
 L=162(11m+b+3).
```
The marked source is still number four. Each input word has its unique split lift and each physical lift carries the common factor from the [original marked prism](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md#physical-weights-and-the-conditional-consequence). The multiplicity parameter has $b+1$ bits, the graph uses $O(m+b)$ logical slots, and the count words have $O(m+b)$ bits.

At the floor the pair XOR has means $2/3$ and zero with a fair first bit. At repetition $2N+31$ with $N$ free bundles and $`0\lt w<2^{-7}`$ the off-floor mass is below $`2^{-217}`$. Consequently an approximate sampler must still separate the signs by more than $1/7$ in mean XOR. A sign decision with error $1/16$ suffices in the other direction by [the same trit and bit rule](learning-one-long-parity-at-a-colored-matching-boundary.md#the-physical-two-name-law).

## The two operations

After fixing the guard to one, arbitrary affine conditions of data rank at most $r$ leave either an empty set or an affine flat $S$ of size $`n\ge M`$. Every crossing occupancy is a known affine function on this slice. Permit the reader also to include or omit the one default independently. This covers affine equations involving the guard as well.

1. A count query returns both integer masses after splitting the pinned set on any **one** additional affine bit, with the default contribution known separately. Use XOR into a public binary register for a coherent count. The extra split does not increase the rank allowed for a sample.
2. A sample query returns one fresh classical boundary word drawn proportionally to multiplicity on the pinned set, or an empty flag at zero mass. It reveals no private completion. This is the [conditional sampling operation](https://arxiv.org/abs/1210.8338) restricted to these sets, with an explicit convention at zero mass.

Allow arbitrary interleaving, measurement and retained work. The algorithms pay for each query. [Quadratic counts](how-many-quadratic-counts-reveal-the-hidden-matching-sign.md) and coherent sample preparation are separate services.

## A reference for each count

Use half a word per point in place of the private affine term, retaining the common term and off-guard word. For each of the two cells of a count name, if $a$ lies outside the span of the pin rows and the extra form, the reference is exact. Translation by a vector annihilating those rows but pairing to one with $a$ exchanges the two signs within the cell. Round any fractional reference count by a fixed rule. A fractional reference requires a nonempty singleton cell and hence a full span. Thus at most $`2^{r+1}`$ supports can change a named answer. The rule is independent of $d$. With $`D=|A|\ge2^{m-1}`$ the exceptional fraction is at most $4/M$.

Conversely pin $r$ coordinates to zero and use the free bits as coordinates on a linear space of size $M$. Write $u$ for the restriction of $a$ to it. At frequency $c$ the signed live count $`T_c`$ satisfies
```math
 2T_c-2W(M[c=0]-1)-M[c=0]=(-1)^d M[c=u].
```
In particular the zero frequency works if the projection vanishes. Scan all frequencies or [search coherently](https://arxiv.org/abs/quant-ph/9605043) for a negative residual, including verification. This gives the count upper bounds with polynomial surrounding work per call as in [the earlier parity search](learning-one-long-parity-at-a-colored-matching-boundary.md#algorithms-at-the-same-cut).

## Two information bounds for adaptive samples

Assume $`M\ge2`$. Temporarily suppress the **live** zero in the samples only. This changes any adaptive output by at most $2s/(WM)$ in variation since each nonempty live flat contains at least $n-1$ nonzero points. Empty live flats and the separate off atom cause no change.

First use public reference counts in the computation. For the sample reference give weight $W+1/2$ to each nonzero live point and weight one to any included default. At empty live flats all versions agree. Otherwise let $P$ be the reference probability on the present atoms and set
```math
 h_a(x)=(-1)^{a\cdot x}\ \text{on nonzero live points},\qquad
 h_a=0\ \text{at the default},\quad
 t=\frac{(-1)^d}{2W+1},\quad \mu_a=\mathbb E_P h_a .
```
The likelihood ratio for one suppressed draw is $`R_a=(1+t h_a)/(1+t\mu_a)`$. It has mean one and
```math
 \mathbb E_P(R_a-1)^2\le W^{-2},\qquad
 \mathbb E_P\left(\sum_a v_a(R_a-1)\right)^2
 \le \frac{2^{r+1}}{W^2}\sum_a v_a^2 .
```
Indeed $`|t/(1+t\mu_a)|\le1/(2W)`$. The centered square is bounded by the uncentered square of the corresponding linear combination of $`h_a`$. Live point mass is at most $1/(n-1)$. Extending the nonnegative sum to the full cube and applying Parseval costs at most $`2^m/(n-1)\le2^{r+1}`$. This argument works for any permitted choice of the next address and any coefficients.

Use all classical transcript branches under the reference operation, recording the measured sample request and reply. Given a fixed history, even a quantum algorithm has the same conditional state for all private parameters with public counts, since every sample is classical. Between successive samples, its next measurement probabilities are thus independent of the parameters conditional on that history. Let $`L_a`$ be the running product of the sample ratios for support $a$ at fixed $d$, with unused steps padded by ratio one. These are nonnegative mean-one martingales. Put $`\Lambda=(1+W^{-2})^s`$. We have $`\mathbb E L_a^2\le\Lambda`$. For the mixture $`\bar L=D^{-1}\sum_a L_a`$, the conditional variance of each increment is at most
```math
 \frac{2^{r+1}}{W^2D^2}\sum_a L_a^2
```
using the pre-draw likelihoods as coefficients. Summing orthogonal increments and using the one-step bound at each time gives
```math
 \mathbb E(\bar L-1)^2\le\frac{2^{r+1}}{D}(\Lambda-1)
 \le\frac4M(\Lambda-1).
```
The two sign mixtures in this reference-count computation therefore have output variation at most $`2\sqrt{(\Lambda-1)/M}`$. The second-moment bound on **each** support will separately control the changes to actual counts.

## Replacing the counts after conditioning

Uniform supports need not stay uniform after seeing the samples. To bound the exceptional query weight, fix the private parameters for analysis and stop an auxiliary computation at the first time $`L_a>T`$ for any fixed threshold $`T>1`$. The stop test is the same function of observed sample history in the reference-count and real-count runs. The actual reader does not need to know $a$. All samples still omit the live zero.

With reference counts and the suppressed sample law for $a$, stop probability is at most $`\Lambda/T`$. To see this, under reference samples the stopped likelihood $`L_{a,\tau}`$ has second moment at most $`\Lambda`$, by conditioning the final likelihood on the stopped history and using Jensen. Stop probability under the suppressed law equals the expectation under reference samples of $`L_{a,\tau}`$ times the stop indicator. On this event $`L_{a,\tau}\le L_{a,\tau}^2/T`$.

At the $`j`$th count of the stopped reference-count run, let the changed weight be the mass on names that give a different reply with support $a$. Before each active count the history has likelihood at most $T$ relative to reference samples. Thus the changed weight averaged over supports and suppressed draws is at most $4T/M$. More explicitly, sum first over reference histories with the completely public oracle, using the conditional query state at each history. The density of each surviving history for each $a$ is its likelihood times its survival indicator. Bound that factor by $T$, then sum over $a$. Each fixed query name contributes at most $`2^{r+1}`$ times its weight before the division by $D$. Stop and inactive branches can contribute zero. Histories here include any classical measurement outcomes. A branch can use fewer than the maximum number of calls.

Couple classical choices until a change, or purify all instruments including the retained classical records and use the [reference-prefix hybrid](https://arxiv.org/abs/quant-ph/9701001). With the private parameters fixed, the gates between consecutive count calls implement identical channels in the two stopped versions, including the same conditional sample operation and stop rule. Group all work before the next count into one such instrument, padding terminated paths by inactive counts. This groups by **number of counts**, allowing the number of intervening samples to depend on previous answers. In the coherent case the norm change at a count is at most twice the square root of the changed weight. The environment copies of measured records keep their branches orthogonal. The mean variation bound between the stopped runs, including the stop flag, is therefore
```math
 B=
 \begin{cases}
  4qT/M &\text{classical},\\[0pt]
  4q\sqrt{T/M} &\text{coherent}.
 \end{cases}
```
The stopped real run has mean stop probability at most $`\Lambda/T+B`$. Removing both stops by coupling until their respective first stops adds at most $`2\Lambda/T+B`$. Combining both signs, the variation between the two uniform-support output mixtures is at most
```math
 \frac{4s}{WM}+2\sqrt{\frac{\Lambda-1}{M}}+\frac{4\Lambda}{T}+4B .
```
For $q=0$ omit the final two terms entirely. No coherent oracle for the likelihood test is assumed in the algorithm.

If $q=0$ and $`s\le\min(WM/128,W^2\log(M)/1024)`$, then $`\Lambda\le M^{1/1024}`$ and $`(\Lambda-1)/M\le1/1024`$ by concavity. Variation is below $1/7$. For general $q$ take $`T=256\Lambda`$. If $`s\le WM/128`$ and $`\Lambda(q+1)^p/M\le2^{-26}`$, the four terms sum to less than $1/7$ for either access rule. Hence for $`(q+1)^p\le2^{-52}M`$ it is necessary that
```math
 s>\min\left(\frac{WM}{128},\ \frac{W^2}2\log\frac{M}{(q+1)^p}\right).
```
When $s=0$ the ordinary count lower follows also directly by taking the likelihood identically one in the changed-weight estimate. At least one call is necessary even for bounded $M$.

## Two ways to use the samples

The first method pins through zero and draws from the live arm. If $d=0$ the probability of zero is at least $1/(2WM)$ and if $d=1$ it is zero. After $8WM$ draws report sign zero precisely if zero has appeared. This gives error below $1/16$, and suffices also for the filtered upper estimate when $`M<64`$ since $`W\ge1`$.

The second method applies for $`M\ge64`$. Choose a uniformly random linear space of size $M$. Generate a random basis by rejecting dependent matrices. Success per try is at least $1/4$ since the independent-column probability is at least the product of $`1-2^{-i}`$ for $`i\ge1`$, with the part from $i=2$ onward at least $`1-\sum_{i\ge2}2^{-i}=1/2`$. Cap at twenty attempts for failure below $1/256$. For a fixed nonzero $a$, the chance of zero projection $u$ is $`(2^r-1)/(2^m-1)\le1/M`$. Count this as failure too.

Use coordinates on this space and sample only with guard one. Conditional on $`u\ne0`$, put $`\mu=-1/(M-1)`$, the uniform mean of every nontrivial character on nonzero words. For every $`c\ne0`$ estimate the mean of
```math
 Y_c(x)=[x\ne0]\left((-1)^{c\cdot x}-\mu\right).
```
The total weight on the space is $Z=(M-1)W+M/2$. By centering on the nonzero words,
```math
 \mathbb E Y_c
 =(-1)^d\frac{M-1}{2Z}
 \left([c=u]+\mu[c\ne u]-\mu^2\right).
```
The true magnitude is at least $1/(4W)$ with sign $(-1)^d$, and the other magnitudes are at most $1/(32W)$. Retain frequencies of empirical magnitude at least $1/(8W)$. Use
```math
 s=\left\lceil512W^2\log(512M/K)\right\rceil .
```
The range length is two. By [Hoeffding's bound](https://doi.org/10.1080/01621459.1963.10500830), the probability of error at least $1/(16W)$ at any specified frequency is at most $`2\exp(-s/(512W^2))\le K/(256M)`$. Thus the true frequency and its sign are retained except with probability at most $1/256$. The expected number of false retentions is below $K/256$, so with another failure probability at most $1/256$ the list has size at most $K$ including the truth. Return an arbitrary sign on overflow.

When $K=1$ read the empirical sign of the sole candidate, with an arbitrary fallback at the empty list. For larger $K$ scan the list or search it for a negative exact residual, computing the ambient linear forms by elimination. A valid list has at most one hit. Pad to the next power of two, scan tiny lists directly, and use eight verified searches for the others. The [same angle bounds](learning-one-long-parity-at-a-colored-matching-boundary.md#algorithms-at-the-same-cut) give error at most $(3/5)^8$ on these searches. Total error remains below $1/16$.

Use a histogram and a fast Walsh transform for $`O(s+M\log M)`$ arithmetic operations in addition to basis changes, on words of polynomial length in $m+b$. A coherent list lookup can use a reversible scan of $K$ entries per invocation. The count upper bound charges each oracle call and leaves this explicit classical preparation and lookup visible. The cheaper sample budget of the two methods can be chosen from public parameters, using integer upper bounds on logarithms when implementing the clock.

## One connection in the original order

In zero-based order put $`B_0=2(9m+b)`$, $`C_0=54(2m+3)`$ and $i=5m+2$. This is the index of the row whose first entry is $`\bar z`$ for sign zero or $`\bar P`$ for sign one. The preceding true occurrence in that cycle is respectively $5m-1$ or $5m+1$. By the [old position formula](learning-one-long-parity-at-a-colored-matching-boundary.md#the-written-input-escape), edge $`e=3C_0+27i`$ has third color
```math
 C_0+18B_0+9(5m-1+2d).
```
It is first in its first two class rows. Thus one can instead read the successor of slot $j=L+e$, or the first endpoint of the ordered prism link $2+27L+3j$. Subtract the ladder length $`4\lceil(3+27L)/6\rceil`$ from that endpoint and divide by twelve rounding down. The result is four plus six times the successor. Subtract $2L$ from the successor and divide by three rounding down to obtain the third color. A reader with this order can decide $d$ before making any count query. Unknown relabellings and arbitrary graph inputs are outside this position formula.

## Evidence

* [Constructor](../experiments/nonzero_multiplicity_on_the_hidden_matching_boundary.py) and [pinned test](../experiments/check_every_small_affine_pin_on_a_diluted_prism_cut.py), b9522ae1. The clean archive ran the test and the f705e0a0 parity regression with Python and the same Z3 dependencies. The independent matching enumerator used endpoint rows and private odd colors, blocking full matchings. Its finite exhaustion relies on Z3. The two-bit support 3 and the three-bit supports 5 and 6 were tested at both signs with $b=m$. On 4,374 and 6,318 labelled edges the public cut snapshots agreed. Across the 12 and 52 possible data flats including empty, the two default choices gave 464 sample-law checks and 3,520 linear count tests. All 822 candidate joins and 12 marker lifts agreed. A separate four-bit pilot at support 11 found 249 right words at either sign.
* [Ordered reader](../experiments/one_ordered_link_on_a_diluted_matching_cut.py), 5053c5c7. Three signed pairs of actual programs had 157,466, 227,450 and 209,954 logical links. Each sign was recovered by exactly one access in each of the three numbered layouts. The last pair has $W=1$. All six trit and coin outcomes per print gave the correct pair counts.
* [Adaptive test](../experiments/check_adaptive_pins_and_filtered_parities_on_a_matching_cut.py), a49ea6d5. Exact backward induction at $m=3$ maximized the two-sample mixture second moment about one, allowing a distinct next flat after each observation. At $r=2$ it was below $0.06212$ for $W=1$ and $0.00176$ for $W=8$. The test checked 120,588 centered probes and 499,758 pinned replies including singleton fibers. At $M=4096$ the fixed $512W^2$ empirical trials for $W=1,2,8$ gave lists of 14 and 21, 25 and 27, 21 and 21 on the two signs. These projections can all be placed on the last twelve coordinates of a 24-bit support with the first twelve ones. One simulated five-count attempt including verification on padding to 32 gave sign-one probability $0.60242462158203125$ when present and zero when absent. These short trials are controls, below the uniform sufficient sample budget.
* [AffinePinnedMatchingCounts.lean](../lean/AffinePinnedMatchingCounts.lean), 768159f3. Use Lean 4.19. Build `ShortParityBoundary`, `FiniteAffineProjectionFourier`, `HiddenColorParityQueries` in order and run `lean --trust=0 -DwarningAsError=true AffinePinnedMatchingCounts.lean` with those modules available. The clean signed build reports only `propext`, `Classical.choice` and `Quot.sound` for `count`, `energy` and `restrictedEnergy`. They check cell exclusion with arbitrary public integer mass and the full and restricted energy identities or bounds. Rational weights follow by clearing denominators. Probabilistic conditioning, stopped hybrids, optimization of the two access rules and graph realization are separate arguments.
