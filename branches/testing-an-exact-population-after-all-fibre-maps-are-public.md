# Testing an exact population after all fibre maps are public

Grant the [hidden input construction](hiding-a-large-prescribed-number-of-satisfying-words.md) at `840e9ad14`. Its fixed count and sparse menu results at exponent $`1/100`$ survive the checks below. A shifted set of allowed inputs, a square estimate for the public maps and a comparison one output bit at a time give **every fixed exponent below one third**. Optimal accuracy remains open.

## Scope

Let $L$ be bit length of a Boolean circuit and let $`I_L`$ be any nonempty set of positive counts at most $`L^\alpha`$, for fixed $`\alpha\gt0`$. Take $`f(0)=0`$ and at $`j\ge1`$ either $`f(j)={\bf1}_{j=1}`$ or $`f(j)=2^{1-j}`$. Put
```math
 F_m(p)=\mathbb E f(\mathrm{Bin}(m,p)),\qquad\space
 V_I=\max_{\lambda}\min_{m\in I_L}\mathbb E_{p\sim\lambda}F_m(p)
```
over laws on the unit interval. A randomized polynomial-size filter with length advice sees all public gates and uses a common coin string on the original inputs. The scores are isolation and nonempty agreement on a fresh uniform [coded parity](one-witness-from-the-average-over-forced-histories.md#one-activated-input), respectively. Choose the mask after the filter. For
```math
 0\lt c\lt1/3
```
a guarantee of score at least $`V_I+L^{-c}`$ on **every** circuit with count in $`I_L`$, for every sufficiently large length, implies $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. The same holds for any score in $`[0,1]`$ of the count capped at $`\lceil\theta\ln L\rceil`$, with its own binomial game, for sufficiently small fixed $`\theta\gt0`$ depending on $c$.

A single specified count larger than the length is allowed. For one count $`m\ge2`$ differentiation gives $`p=1/m`$ for isolation and $`(1-p)/(1-p/2)=2^{-1/(m-1)}`$ for the other objective. The filter can then know $m$ from advice. For a menu there must be the same filter across counts. The [finite sampler](the-independent-retention-game-at-every-polynomial-witness-bound.md#uniform-lower-comparison) with just the listed constraints reaches the benchmark to any inverse-polynomial precision given the list and payoff values. It uses an input-independent random predicate. The hardness direction permits dependence on the entire circuit.

For the [arity result and sublinear length bounds](how-well-can-an-arbitrary-filter-separate-two-witnesses.md) every fixed positive exponent was already available. For [all counts in an interval](the-independent-retention-game-at-every-polynomial-witness-bound.md) the earlier argument covers $`c\lt1/2`$ by moving the population. Its reroll estimate alone does not give the required count exactly.

## Independent checks of the original accuracy

At `840e9ad14`, the relative-error sample estimate for each pattern has exponent at least a constant times
```math
 P^{0.62-0.26-(\ln2)/2}.
```
The power is positive after imposing the smallest pattern probability. This suffices for a union over $`\exp(O((\ln P)^2))`$ events. The distinct-output-coordinate estimate in (1) there needs no independence for pairs sharing their second coordinate. Those contribute at most $`X|T|/Y^2`$. The truncated interpolation in (3) pays both tails. With the parent's constants, $`-\ln(3e/10)/2\gt0.1`$ and $`1/80-(\ln2)/512\gt1/100`$. In the latter comparison apply the binomial tail bound before adding the total variation error.

[An incidence count](../experiments/averaging_fibre_probabilities_before_retaining_an_exact_population.py) enumerates all graph regions with multiplicity on the four by four grid. For each subset count its containing regions. Sum those counts over the subsets of size $j$ of each filter $T$ and invert the resulting binomial moments. This tests the [original census](../experiments/hiding_a_prescribed_number_of_words.py) without the orbit classification. All $`256`$ shears and $`65536`$ filters give the following maxima.

| Active inputs | Distinct regions | Singleton | Forcing proxy | Total variation from binomial |
| --- | --- | --- | --- | --- |
| $3$ | $`560`$ | $`1027/2048`$ | $`657/1024`$ | $`33/512`$ |
| $4$ | $`1676`$ | $`1037/2048`$ | $`20713/32768`$ | $`31/256`$ |

The signed archive at `35833daca` also reproduces the $`64`$ polarity tests, $`40`$ intermediate tables and $`1275`$ coefficient inequalities. A [separate four-map test](../experiments/trying_every_retained_set_after_the_shears_are_exposed.py) fixes the public list $`g(y)=ay`$ over the four-element field and keeps three inputs. If the filter sees the chosen map it can isolate with certainty by keeping one complete fibre. With only the list visible the maximum is $`0.6015625`$. Reusing the first output bit as the second raises it to $`0.6875`$.

## A single list of tests for every count

Choose rational exponents $`c\lt b\lt g\lt1/3`$, an integer $s$ with $`1/s+g+2b\lt1`$ and an even integer $`K\ge2`$ with $`g\gt b+2\alpha/K`$. Starting with padded unique source length $`\ell`$, put
```math
 P=\ell^s,\qquad G=2^{\lceil g\log_2 P\rceil},\qquad\space
 \epsilon=P^{-b},\quad J=\lceil 4\ln P\rceil.
```
Use a common attainable padded length $`P\le L\le2P`$. For every width $r$ needed for any $`m\le(2P)^\alpha`$, take $`X=2^r`$ the least power of two strictly larger than $m$. Thus $`m\lt X\le2m`$. Use the same universe of $`U=2^d`$ raw tags at all widths. Split the bits as $`t=(u,y)`$ with $r$ bits for $u$ and the remaining bits for $y$. Write $`Y=U/X`$. Choose $`d=O_{\alpha,c}(\log P)`$ large enough that
```math
 d-r\ge K\max(r,\log_2 G)
```
at every width. The lists below are public.

**Shears.** Use $G$ maps $`x_i(t)=u\oplus g_i(y)`$. Read $K$ consecutive words of $y$ as polynomial coefficients over the binary field of size $`\max(X,G)`$. Evaluate the polynomial of degree below $K$ at point $i$ among $G$ distinct points and project to $r$ bits to get $`g_i(y)`$. Under the uniform law of raw tags, the $`x_i`$ are uniform and $K$-wise independent by interpolation, even conditional on $u$. We only need this property on the unfiltered universe.

**Active cells.** Use the parent's disjoint blocks $`[2^j,2^{j+1})`$ corresponding to set bits of $m$ and omit zero. XOR this union by a uniform shift $v$ on the $`\log_2 H`$ high bits, where $`H=\min(X,G)`$. Call the result $`A_v`$. For every cell $x$,
```math
 \left|\Pr_v(x\in A_v)-m/X\right|\le 1/G. \qquad (1)
```
When $`H=X`$ the probability is exact. Otherwise blocks of size at least $`X/H`$ fill complete high-bit classes. The smaller ones together lie in the single class with high bits zero. Precommit the membership tests for every block and zero, each shift and shear. Excluding the unwanted blocks needs no list indexed by counts.

**Output bit lists.** For each width fix a list of
```math
 D=\lceil \epsilon^{-2}(1+\ln P)^3\rceil
```
Boolean functions on $X$ cells such that on every nonempty subset of at most $J$ cells the sign of the parity has absolute mean at most $`\epsilon`$ for a uniform list entry. Independent polynomials of degree below $`\min(J,X)`$ over the field of size $X$, with one fixed nonzero linear output bit, suffice with positive probability. For any specified parity the independent samples are fair by interpolation, so the failure probability is at most $`2\exp(-D\epsilon^2/2)`$. There are at most $`(J+1)X^J`$ tests per width. All entries have polylogarithmic descriptions and evaluation cost.

**Choosing the region.** Independently choose the shear index $i$, the shift $v$ and one list index for each output bit, uniformly. Require
```math
 x_i(t)\in A_v,\qquad y_j=h_j(x_i(t))\quad(1\le j\le\log_2 Y).
```
Precommit each possible equality at every shear. Each active $x$ gives exactly one $y$ followed by exactly one $`u=x\oplus g_i(y)`$. This gives exactly $m$ different tags, including at the smallest widths.

Each Boolean test selects one of two unique sources at its own shared witness register. In the initial circuit both slots are independent unique YES instances. Require the selected source to accept. Thus every tag has precisely one full word. Enforce a test by replacing the forbidden slot by a NO instance with the same layout. The total length before padding, including addresses and registers, is at most
```math
 \ell (G^2+GD)\,\mathrm{polylog}\,P=o(P).
```
All widths coexist irrespective of which count is later requested. The lists can be fixed as advice. The tester can enumerate even the full tag universe in polynomial size in $`\ell`$.

## What one biased bit plane costs

Fix the initial circuit and coins, hence an arbitrary retained set $T$ of tags. At fixed shear and shift compare the overlap $Z$ to the law obtained by replacing every output function by a fully random function, independently. Change one bit plane at a time conditional on all the others. The overlap is then a fixed offset plus a sum of signed Boolean literals on distinct cells of the remaining plane. This reduction needs independence of the list indices across planes.

The full pattern estimate from [Naor and Naor, Theorem 2.1](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bias.pdf#page=6) can charge the square root of the number of patterns. Instead bound just the atoms used or the absolute sum of the Fourier coefficients of a payoff. On at most $J$ literals each atom changes by at most $`\epsilon`$, since its signed parity expansion has absolute coefficient sum one. Negating any subset preserves the bias bound.

Take $`k=\lceil\theta\ln L\rceil`$ with $`0\lt\theta\lt1`$ small enough that for all sufficiently large $P$,
```math
 \sum_{a=0}^{k-1}\binom Ja\le P^{(b-c)/2}.
```
Such a choice follows from $`(eJ/k)^k`$ for the sum through $k$. For at most $J$ literals, a payoff in $`[0,1]`$ of $`\min(Z,k)`$ can be centered at its capped value. Only the displayed number of atoms matter. With more literals, keeping only the first $J$ gives an upper bound on the probability of being below the cap in either law. The total change per plane is at most
```math
 2P^{(b-c)/2}(2^{-J}+\epsilon).
```
Thus all planes cost $`o(P^{-c})`$. This includes singleton isolation for $`k\ge2`$.

For forcing, the cap may be too low to discard the tail at the desired precision. Use $`2(2^{-Z}-{\bf1}_{Z=0})`$ directly. Each factor $`2^{-\mathrm{literal}}`$ equals $`(3\pm\chi)/4`$ for a single sign $`\chi`$, again of absolute coefficient sum one. With at most $J$ literals the two expectations inside parentheses each change by at most $`\epsilon`$. With more, both random variables are bounded by the product on any first $J$ literals. Its mean is at most $`(3/4)^J+\epsilon`$ under either law. The summed cost remains $`o(P^{-c})`$.

## The price of balancing a histogram

Write $`p=|T|/U`$, $`q_{ix}=\Pr(t\in T\mid x_i(t)=x)`$ under the uniform raw law, and
```math
 B_i=\sum_x(q_{ix}-p)^2,\qquad\space
 D_{iv}=\sum_{x\in A_v}(q_{ix}-p).
```
After the bit comparisons, conditional on $`i,v`$ the occupancy is a sum of independent Bernoulli variables with probabilities $`q_{ix}`$ on the active cells. For any payoff $a$ in $`[0,1]`$ put $`F(z)=\mathbb E a(\mathrm{Bin}(m,z))`$. Its conditional expectation on this sum differs from
```math
 F(p)+F'(p)D_{iv}/m
```
by at most $`B_i+D_{iv}^2`$.

Indeed set $`\bar p=p+D_{iv}/m`$. Choose probabilities $`u\gt\bar p\gt w`$ and replace them by $`\bar p,u+w-\bar p`$. The new pair stays in the unit interval. Conditional on all other trials, the change is the product change times a second difference of the payoff, bounded in absolute value by
```math
 2(u-\bar p)(\bar p-w)\space
 =(u-\bar p)^2+(w-\bar p)^2-(u+w-2\bar p)^2.
```
At least one further probability now equals the mean. Telescoping charges at most $`B_i`$ to reach the common probability $`\bar p`$. Each partial derivative in one Bernoulli parameter is a first difference and the mixed derivatives are second differences. Thus $`|F'|\le m`$ and $`|F''|\le 2m(m-1)`$, giving the stated remainder even at $`m=1`$. The incidence program tested $`1286`$ rational histograms, $`6390`$ balancing moves and $`4608`$ block and shift sizes. The ratio of variation distance to the sum of initial squared deviations reaches one.

## Averaging with the same exposed filter

The following three estimates apply to every $T$.
```math
 \mathbb E_i B_i\le Xp(1-p)/G,\qquad\space
 |\mathbb E_{i,v}D_{iv}|\le Xp/G,\qquad\space
 \mathbb E_i D_{iv}^2\le C_K X^2 p^{2-2/K}/G. \qquad (2)
```
For the first, the centered functions $`q_{i,x_i(t)}-p`$ on uniform tags are pairwise orthogonal and their inner products with $`\mathbf{1}_T-p`$ equal their own squared norms. Subtract their sum from $`\mathbf{1}_T-p`$ and use nonnegativity of the residual square. For the second, sum (1) weighted by $`q_{ix}`$ and use $`\sum_x q_{ix}=Xp`$.

For the third fix $v$ and use $`W_i(t)={\bf1}_{x_i(t)\in A_v}-m/X`$. Then $`D_{iv}=X\mathbb E_t[{\bf1}_T W_i]`$. For every real unit vector $z$ the moment of order $K$ of $`\sum_i z_iW_i`$ is bounded by a constant depending only on $K$. In its expansion a singleton index gives zero by independence. For each partition of the positions into groups of sizes $`a\ge2`$, dropping distinctness bounds the absolute contribution by a product of terms $`\sum_i|z_i|^a\le1`$. Hölder gives
```math
 \left|\sum_i z_iD_{iv}\right|\le C_K^{1/2} X p^{1-1/K}.
```
Maximize over $z$ and square. [Lean](../lean/ExposedFibreSquares.lean) checks the weighted orthogonality estimate and the two-parameter cost separately in `bessel` and `balance`.

For $`mp\le10\ln P+1`$, the three right sides in (2) are $`o(P^{-c})`$ since $`X\le2m`$ and $`g\gt b+2\alpha/K`$. The linear Taylor term uses the **signed** average over shifts and shears. Bounding its absolute value before averaging would lose accuracy. Thus the ideal occupancy histogram, averaged over the hidden choices at this fixed $T$, is within $`o(P^{-c})`$ in total variation of the binomial histogram.

When $`mp\gt10\ln P+1`$, fix a subset of $T$ with $`10\ln P\le mp'\le10\ln P+1`$ at its new density $`p'`$. This is possible since $`m/U\le1`$. Its ideal occupancy $`Z'`$ never exceeds the original. The expectation of $`2^{-Z'}`$ in the binomial comparison at the new parameters is at most $`P^{-5}`$ and its lower tail below $k$ is at most $`2^kP^{-5}`$. Apply the low-mean comparison **after** those two bounds. Both the ideal overlap and its binomial comparator have negligible mass below the cap, and their forcing proxies are bounded in mean by twice the corresponding negative power expectations. The bit comparisons already apply at every density.

## One challenged slot

Use the [finite dual law](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#the-finite-independent-retention-game) on the menu independently of all positive sources and filter coins. The density $p$ is common across counts. The preceding bounds give initial regional score at most $`V_I+o(L^{-c})`$. At the final circuit precisely the region survives, so a putative guarantee would give at least $`V_I+L^{-c}`$ on average. The mask proxy error at the initial end is negligible. Distinct words through twice the code order give independent parities, and agreement on more words requires agreement on the first such batch. The arity is at least $`\ell`$, so order growing as log squared makes this error smaller than every inverse polynomial in $L$.

Compare only the same regional words through a fixed sequence of slot replacements with idle steps elsewhere. Every one of those words uses only unmarked witnesses. An unused source may read a nonzero register. Evaluate all its gates on the retained word and the supplied circuit, without asking for the challenged witness. The choice of marked positions is independent of the sources. For arbitrary independent unique YES and NO source laws, averaging fixes a position and all data except its source, including the remaining witnesses, filter coins, count, region and any mask. Some such tester has inverse-polynomial advantage since there are polynomially many slots. For real payoffs first round to error $`o(L^{-c})`$ and compare with a uniform dyadic threshold. This gives the same Boolean tester conclusion.

The [unique-source minimax argument](testing-an-arbitrary-isolator-on-one-shared-register-per-table.md#charging-the-full-output-circuit) yields the claimed nonuniform implication. The tester may depend on the source laws before minimax. Efficient sampling of the dual law and uniform construction of the public lists are not needed. The result does not predict the forced value. It gives no class separation and uses no quantum premise.
