# Hiding a large prescribed number of satisfying words

December 15, 2026. Working argument for `hiding-an-exact-large-witness-count-in-a-public-circuit`. Family 947.

Let $L$ denote circuit description length. A randomized procedure sees the entire circuit, may take polynomial advice by length and uses a common random string to compute a retention bit on any satisfying word in polynomial size. Its score is one of the following.

* The number $Z$ of retained solutions is exactly one.
* The retained words are nonempty and force the same answer to a fresh uniformly random parity of the [odd-power tags](one-witness-from-the-average-over-forced-histories.md#one-activated-input), drawn after retention.

**Exact counts.** If the procedure is guaranteed to beat the best independent retention probability by at least $`L^{-1/100}`$ on every circuit with exactly $m$ solutions, at every sufficiently large length, then $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. Here $`m=m(L)`$ is any positive integer at most $`L^\alpha`$ for any fixed $`\alpha\gt0`$. The procedure may know $m$. It can fail on both neighboring counts. For $`m\ge2`$ the two benchmarks respectively are

```math
 (1-1/m)^{m-1} \longrightarrow 1/e,\qquad
 (2-2^{-1/(m-1)})^{1-m} \longrightarrow 1/2 .
```

Indeed the two functions for independent retention at probability $p$ are
$`mp(1-p)^{m-1}`$ and $`2((1-p/2)^m-(1-p)^m)`$. Differentiate to get $`p=1/m`$ and $`(1-p)/(1-p/2)=2^{-1/(m-1)}`$. For the second score, the independent calculation uses the proxy $`2^{1-Z}`$ at positive counts, explained below. Both benchmarks are one at $`m=1`$.

**Sparse promises.** More generally take any nonempty set $`I=I_L\subseteq\{1,\ldots,\lfloor L^\alpha\rfloor\}`$. Write $`f(0)=0`$ and $`f(j)={\bf1}_{j=1}`$ or $`f(j)=2^{1-j}`$ on positive counts. The same implication holds for a guarantee of $`V_I+L^{-1/100}`$ on every input whose count is in $I$, where

```math
 V_I=\max_\lambda\min_{m\in I}
 \mathbb E_{p\sim\lambda}\mathbb E f(\mathrm{Bin}(m,p)).
```

The maximization allows mixtures on the unit interval. A sampler with length advice can reach this benchmark from below to any prescribed inverse-polynomial precision by [independent fingerprint coins](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#the-finite-independent-retention-game). When the count list is uniformly computable, the [finite update method](the-independent-retention-game-at-every-polynomial-witness-bound.md) works with just the listed constraints. Advice can encode the list in all cases. The proof below gives no procedure for predicting the value of a forced parity.

The point of the construction is a **single public circuit layout** with fewer source slots than the largest allowed counts can require. After the layout, sources and arbitrarily chosen filter are fixed, a random region of **exactly** the requested size can be selected on the large-count layer. The overlap with the filter mimics the whole distribution of small counts. A graph of a function with a public input coordinate fails, since taking all outputs at one input isolates perfectly. We hide the input coordinate by changing which public tests are enforced.

## What is granted

[Ben Daniel v1, Theorem 1.2 and Proposition 3.11](https://arxiv.org/pdf/2609.29302v1#page=2) give the circuit-dependent isolation comparisons. Use the [two-word and short-list argument](how-well-can-an-arbitrary-filter-separate-two-witnesses.md) for sublinear powers, and the [independent comparison for every count in an interval](the-independent-retention-game-at-every-polynomial-witness-bound.md) for the stronger accuracy available there. Its large-population step can change the count. [Chao, Xu and Zakharov v1, Theorem 1.3 and Lemma 4.1](https://arxiv.org/pdf/2607.25920v1#page=6) bound singleton intersections with random affine flats. Here the region may have prime size and the same retention density must work on the entire menu.

Searching for stratified sampling and almost independent bits led to [Alon, Goldreich, Håstad and Peralta, Theorem 2](https://johanhastad.se/almostindep.pdf#page=11). The relevant quantity is the maximum error for a pattern on a small set of inputs. A bit plane may have a huge number of coordinates. We give an elementary nonuniform construction with small circuits for accessing individual coordinates. The linked check `r1827` suggested the disjoint groups below to remove the cost of a menu and separately tests sharper accuracy on the original two payoffs. This note proves the clipped distribution estimate directly.

## Layout

Let $\ell$ be the padded size of a source with one witness or none. Set $`P=\ell^{100}`$, take an attainable padded length $`P\le L\le2P`$, and use all tags in a binary universe of size

```math
 U=2^d,\qquad d=\lceil (2\alpha+5)\log_2(2P)\rceil .
```

Use any fixed rational upper bound for the exponent if needed. The layout includes every width needed up to $`(2P)^\alpha`$ and is chosen before padding. Each public Boolean predicate on tags selects one of two independent source slots with a shared $\ell$-bit witness register for that pair. Require the selected source to accept its register. In the all-positive circuit there is one full word per tag. Replacing the source for the forbidden outcome by a NO instance enforces that predicate, without changing any surviving word. All gate positions are retained. Simultaneous tests use separate registers.

For $`m\le P^{13/100}`$ include the [short table layer](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#short-descriptions-for-length) on these same tags. With a uniform $m$-subset, maps into at least twice the maximum small count, and $`d+\lceil 3\log_2 P\rceil`$ maps, the chance of any extra survivor is at most $`P^{-3}`$. This is averaged over maps for a subset drawn independently. Sampling the subset with replacement changes probabilities by at most $`m^2/U`$. Use this ideal subset for the score throughout and charge failures at the final step only.

For larger $m$ use the least power of two $X$ **strictly greater** than $m$. Thus $`m\lt X\le2m`$. Split the same tag into $`(u,y)`$ from binary spaces of sizes $X$ and $`Y=U/X`$. We identify the bit strings with integers starting at zero. Use $+$ for bitwise XOR here. Choose one of several maps $g$ and set

```math
 x=u+g(y).
```

Choose a set $A$ of $m$ inputs by retaining the groups $`[2^j,2^{j+1})`$ whose corresponding bit $j$ of $m$ is set. Leave out zero. For each $g$ the layout has membership predicates on each group and on zero, so whole unwanted groups can be excluded independently. Finally require

```math
 x\in A,\qquad y_i=h_i(x)\quad(1\le i\le \log_2 Y).
```

For each output bit choose a function independently from a common public list. Each possible test $`y_i=h(x)`$ at each $g$ is one predicate. The region has exactly one point for each $`x\in A`$. First compute $y$ and then $`u=x+g(y)`$. No auxiliary selector is supplied to the pruner. Only the disabled source slots distinguish the final circuit from its all-positive version.

## Two public lists

Take $`\epsilon=P^{-0.13}`$ and $`K=\lceil(\ln P)/2\rceil`$. All requirements on the lists are simultaneous and hold independently of the retained set.

1. Take $`\lceil P^{0.27}\rceil`$ independent uniform binary affine maps $g$ to the $x$ space. For distinct tags the chance of equal input coordinates is at most $`1/X`$. For tags with different $y$ coordinates the two inputs are independent and uniform. Thus the indicators of membership in $A$, centered at $`m/X`$, have expected product zero for such pairs. Fix a list on which the empirical collision probabilities and these empirical centered products are within $\epsilon$ of their expectations for all pairs and every applicable $A$. This holds with positive probability by the bounded independent sum estimate, since the number of constraints is polynomial in $P$ and $`P^{0.27}\epsilon^2=P^{0.01}`$. The sets $A$ used here number at most $X$.
2. On the field with $X$ elements take $`\lceil P^{0.62}\rceil`$ independently sampled polynomials of degree below $K$, reading one fixed nonzero binary linear coordinate of their values. The probability of any pattern on $j$ distinct inputs with $`j\le K`$ is $`2^{-j}`$ by interpolation. Fix the list so that every empirical probability has **relative** error at most $\epsilon$. Indeed there are at most $`(K+1)(2X)^K`$ patterns, and the multiplicative Chernoff exponent is at least a constant times
$`P^{0.62}2^{-K}\epsilon^2=\Omega(P^{0.36-(\ln 2)/2})`$, a positive power. Repeated entries are allowed.

There are logarithmically many widths. Field arithmetic, bit extraction and the tests all use polylogarithmic size per predicate, by direct arithmetic in a fixed polynomial basis. With the paired sources and their addresses, all layers together use
$`O(P^{0.89}\ell\,\mathrm{polylog}\,P)=o(P)`$
bits of description. Inputs include at least $\ell$ bits, enough for the tag order in the forced comparison. Fixing the lists is legitimate in a nonuniform tester.

## The distribution after seeing the filter

Fix any retained set $T$ of $b$ tags on the all-positive graph. It may depend on every public list and source. Put $`p=b/U`$, $`\lambda=mp`$. Draw $g$ uniformly from its fixed list. For $`x\in A`$ put

```math
 q_x=\frac{|\{y:(x+g(y),y)\in T\}|}{Y},
 \qquad \nu=\sum_{x\in A}q_x .
```

If the output bits were fully independent functions, the overlap would be a sum of independent Bernoulli variables with probabilities $`q_x`$. We have $`\nu\le b/Y\le2\lambda`$. Counting ordered pairs in $T$ gives

```math
 \mathbb E_g\sum_{x\in A} q_x^2
 \le \frac{b+(1/X+\epsilon)b^2}{Y^2},
 \qquad
 \mathbb E_g(\nu-\lambda)^2
 \le \frac{Xb+\epsilon b^2}{Y^2}.
 \qquad (1)
```

In the first estimate drop the restriction to $A$ before counting collisions. In the second use $`\lambda=(m/X)b/Y`$. Each retained tag has at most $X$ partners with the same $y$, including itself, and we bound each such centered product by one. For all others use the uniform list estimate.

Suppose first $`\lambda\le(\ln P)/40`$. The fully independent count differs in total variation from $`\mathrm{Bin}(m,p)`$, averaged over $g$, by at most

```math
 \mathbb E_g\left(\sum_{x\in A}q_x^2+|\nu-\lambda|\right)+mp^2
 = O(P^{-0.065}(1+\ln P)^2).
```

Indeed compare each Bernoulli of parameter $s$ with a Poisson variable of mean $s$. Their total variation is $`s(1-e^{-s})\le s^2`$ by examining mass one. Couple Poisson sums with means $\lambda$ and $\nu$ by adding the excess. Use (1), Cauchy–Schwarz, $`X\gt m\gt P^{0.13}`$ and $`X/Y\le P^{-4}`$ for large $P$.

**Returning to the short lists.** Conditional on $g$, let $Z$ denote the actual overlap and $W$ its fully independent counterpart. For every $`j\le K`$,

```math
 \left|\mathbb E\binom Zj-\mathbb E\binom Wj\right|
 \le \eta\,\mathbb E\binom Wj,\qquad
 \mathbb E\binom Wj\le \nu^j/j!,\qquad
 \eta=O(\epsilon\log P).
 \qquad (2)
```

For a specified $j$-subset of $A$, multiply the pattern estimates over independent output bits, then sum over acceptable tuples of their $y$ values. The relative error is bounded by $`(1+\epsilon)^{\log_2Y}-1`$. Sum over the input subsets. Repetitions of output values cause no problem since the inputs are distinct.

For any $`a:\mathbb N\to[0,1]`$ define $`c_j=\sum_{i=0}^j(-1)^{j-i}\binom ji a(i)`$. Binomial inversion gives $`a(n)=\sum_{j=0}^n c_j\binom nj`$ and $`|c_j|\le2^j`$. Truncate before $K$. The remainder vanishes for $`n\lt K`$ and for $`n\ge K`$ has absolute value at most

```math
 1+\sum_{j\lt K}2^j\binom nj
 \le 3^K\binom nK ,
```

using $`\binom nj\le\binom nK\binom Kj`$ for the displayed indices. Consequently the discrepancy on any such payoff is at most

```math
 \eta e^{2\nu}+(2+\eta)3^K\nu^K/K!
 \le \eta P^{1/10}+(2+\eta)(3e/10)^K
 =o(P^{-1/100}).
 \qquad (3)
```

Here $`\nu\le(\ln P)/20`$. This proves the full distribution comparison at low mean uniformly in the filter.

**Larger means.** Take a subset of $T$ with $`\lfloor U(\ln P)/(40m)\rfloor`$ elements. Its mean $\lambda'$ is within $`m/U`$ of the threshold. Its actual overlap $Z'$ is at most $Z$ for every choice. By (3) and the preceding comparison,

```math
 \mathbb E 2^{-Z}\le\mathbb E 2^{-Z'}
 \le e^{-\lambda'/2}+o(P^{-1/100})=o(P^{-1/100}).
```

The binomial comparator satisfies the same bound. This suffices for both original fees, each at most $`2^{1-Z}`$. In fact the distributions of the counts **capped** at $`J=\lceil(\ln P)/512\rceil`$ differ by $`o(P^{-1/100})`$ in total variation at every mean. To see this use the low-mean comparison directly on the event $`Z'\lt J`$. Bound its binomial probability by $`2^J e^{-\lambda'/2}`$, with $`1/80-(\ln2)/512\gt1/100`$. The total variation error is added **after** this bound. Thus both capped variables are concentrated at their common cap. On the small-count layer the ideal region has the stronger sampling-without-replacement estimate already given.

## From the statistic to the nonuniform consequence

Fix length $L$. Take a dual distribution on $I$ whose average of the binomial fees is at most $`V_I`$ for every $p$, as in the [finite game](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#the-finite-independent-retention-game). First sample all positive sources independently from any distribution on unique YES instances and fix the filter coins. Every possible count uses this **same** graph, so $`p=|T|/U`$ is common. Draw the count from the dual, and choose the corresponding region as above. Its expected fee is at most $`V_I+o(L^{-1/100})`$. For a fresh mask, independence on the first $`2t`$ words of code order $t$ makes the proxy exact through that count. Beyond it the actual and proxy scores are both at most $`2^{1-2t}`$. With the [logarithm-squared order](one-witness-from-the-average-over-forced-histories.md#one-activated-input) this is negligible.

Now replace the disabled sources independently from any distribution on NO instances. The promised final fee is at least $`V_I+L^{-1/100}`$, less at most the small-layer error. Score **only the same regional words** at every step. At a positive step in the telescoping difference, fix all data except the challenged source, including the region, the witnesses of all unmarked slots, coins and any mask. A challenged slot was marked, so the entire regional word list is fixed. The tester can evaluate the chosen filter on at most $`(2P)^\alpha`$ such words, using the full changed description. The number of steps, cost per step, advice length and inverse advantage are polynomial in $\ell$, even if the word list is longer than $L$. No evaluation is requested on the witness for the challenged slot.

Apply the [finite minimax and unique-to-general argument](testing-an-arbitrary-isolator-on-one-shared-register-per-table.md#charging-the-full-output-circuit). A distribution of testers separates every unique YES from every NO. Polynomially many samples fixed simultaneously at each length suffice by concentration. This gives the stated circuit containment. The same proof works for any bounded payoff of the capped count, using its own binomial game and polynomially precise payoff values as advice. For a real score one can compare a dyadic approximation with an independent random threshold before averaging. No uniform SAT algorithm is inferred.

## Checks

[The finite program](../experiments/hiding_a_prescribed_number_of_words.py) takes all $256$ maps from four outputs to four input shifts, and independent unrestricted bit tables. Translating each of the four columns and permuting the columns gives $210$ classes covering every one of the $65536$ filters. For three inputs the largest singleton probability is $`1027/2048`$. For four it is $`1037/2048`$. Both exceed the corresponding independent benchmarks at this very small output width. A fixed visible shear lets the filter take all outputs at one kept input and reach one.

To track a hostile choice as $Y$ increases, take the filter $`u=0`$. For a fully random shear and table, $r$ specified input hits require distinct output values, since equal outputs would require the same input. Their joint probability is $`(Y)_r/(YX)^r`$ with a falling factorial. At $`X=m=4`$ the singleton probability decreases from about $0.506348$ at $`Y=4`$ to $0.421944$ at $`Y=4096`$, against $`27/64`$. This control uses all four inputs without a truncation predicate.

A tiny clause implementation fixes two choices of the low bit, a common high bit and the tests for a third point. All $40$ intermediate lists preserve the prescribed words. A description-sensitive statistic changes eight times. On each final three-word case used for the signed replay, all eight original words, both polarities of the same mask and both proposed answers were checked on $17799$ names and $69602$ base rows. The $64$ verdicts agree. The code also checks $1275$ interpolation bounds. [Lean](../lean/HiddenInputFibres.lean) verifies the finite weighted estimates for (1) from pair and row bounds and the coefficient charge in (3). The code and these lemmas leave the probability construction and complexity transfer as mathematical arguments. No priority claim.
