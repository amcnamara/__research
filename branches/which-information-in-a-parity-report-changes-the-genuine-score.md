# Which information in a parity report changes the genuine score?

December 17, 2026. BIAS, family 947, r1880.

A report attaining the sufficient constant must create dependence between the old solution and fresh measurement rows. One can subtract what the report reveals about the solution alone. In fact even the dependence left on a single uninspected bank of rows must pay for **all the information about the address** revealed given the solution and the other banks, up to exponentially small error. This applies to an arbitrary joint algorithm. At the sufficient constant, the required lower bound has order $`k/m^2`$ bits.

The leading dependence bound for small contrasts is sharp. But a fixed reversible change to the reported parity can preserve this cost exactly while reducing both signed means to zero, for each pair individually. Direct search for both genuine solutions can pay the cost. There is no running-time lower bound or class conclusion.

## Fix the banks before the report

Use the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at $`c=1`$, $`m=2^k`$. On any fixed unique old instance complement the $`M=\lfloor m/k^3\rfloor`$ old names by independent flips in the old clauses alone. Thus the old solution $X$ is uniform. Fix a good core and layout including outer signs and indexing independently. Use the full unconditioned generator, including failed calls, and an arbitrary randomized reader with its private randomness hidden.

Let $`b=26k`$. In the measurement of each address bit set aside the **first** $`h+1`$ private summands. Collect the summand with index $i$ across all bits into bank $`Q_i`$, a uniform binary matrix of size $`b\times(M+1)`$ including the constants. Let $Q$ consist of all these matrices and $D$ of every other generator coin, including any independent public randomness. Conditional on $D$ the old solution and all the banks are still independent uniform. Write $Z$ for the actual aggregate of the $b$ measured bits, before the power map.

Use the effective report $T$. Keep the ordinary mask on the array, the positions in the correction and their truth table. Replace malformed behavior by a fixed action. The correction uses at most $h$ physical positions. All other ordinary parity positions cancel. Thus for fixed $h$ the alphabet has size $`2^{O_h(k^4)}`$, even if reading the clauses, recompiling and choosing the answer took unbounded work. No private coins or input-dependent status flags are appended.

As in the [timing test](the-time-of-the-first-answer-on-an-old-product.md#experiment-and-information), take $`j=j(T)`$ to be the first bank with none of its private prefixes, answers or copies in the correction. This index exists by the tap cap. Put $`Q^-=Q_{-j}`$. With
```math
 G=(X,D,T,Q^-),\qquad Z=Q_j(1,X)+z_0(X,D,Q^-)
```
the genuine score $S$ is a function $`s_G(Z)`$. Indeed at a proposed address solve for the missing answers and recompute the subsequent sums and gates, including aliases. Unrecomputed private sites cannot affect the score. The report stays fixed. Include the distinct-hit indicator in $`s_G`$ at its own argument. Thus $`A=\mathbb E_U s_G(U)`$ for independent uniform $U$ is the fresh mean. Neither $G$ nor this evaluation is granted to the algorithm.

## Which charge is necessary

All entropies are in bits. With $`\eta=2^{-M/2+O_h(k^4)}`$ one has
```math
\begin{aligned}
 b-H(Z\mid G)&\le K+\eta,\\[0pt]
 K&=I(X;Q_j\mid D,T,Q^-)\le I(X;Q\mid D,T)\\[0pt]
  &=I(X;T\mid D,Q)-I(X;T\mid D).                         \qquad (1)
\end{aligned}
```
The last identity uses independence **before** reporting. The inequality for $K$ is the chain rule separately at each fixed report and exterior, first exposing the other banks. There is no claim that the selected bank remains uniform after conditioning.

The first term on the last line is the report charge in [r1875, equation (3)](charging-the-information-revealed-before-the-printed-parity-is-chosen.md#three-prices), `a96bcfe35`, with its exterior split here into $`D,Q`$ and the same report convention on both sides. A full physical mask can be projected to our report for that earlier inequality. Here (1) is for the effective report itself. Appending data can change the difference of the two charges in either direction. For a report consisting just of the choice of two fixed actions by one old bit, both terms equal one and the difference is zero.

### Posterior calculation

Write $P$ for the true joint law. In a comparison law $R$, keep $G$ with precisely its true distribution. Draw the remaining bank from its posterior given $`D,T,Q^-`$, independently of $X$ there. Relative entropy from $P$ to $R$ on these variables and the bank is $K$.

Fix a report $t$, hence its index $j$, and fix $`D=d,Q_{-j}=q^-`$. Use the probability
```math
 \pi=P(T=t\mid D=d,Q_{-j}=q^-),
```
with that specific index held fixed even in the denominator. Skip zero masses. In this slice let $p$ and $g$ be the two posterior probability mass functions of $X$ and $`Q_j`$. If $N$ is the number of possible matrices, Bayes gives
```math
 \max_x p(x)\le 2^{-M}/\pi,\qquad
 \sum_q g(q)^2\le \max_q g(q)\le 1/(N\pi).
```
For each $x$ choose any subset of addresses, possibly depending on all fixed data. Center its membership indicator at the uniform address mean to form a row $`r_x(q)`$ by evaluating at $`q(1,x)+z_0(x,d,q^-)`$. Distinct augmented inputs are linearly independent over the binary field, so these rows are orthogonal under uniform $q$ and have squared counting norms at most $N$. Cauchy–Schwarz gives
```math
 \left|\sum_q g(q)\sum_x p(x)r_x(q)\right|^2
 \le \frac{N\sum_x p(x)^2}{N\pi}
 \le 2^{-M}/\pi^2 .
```
Choose the positive discrepancy set separately for each $x$. Multiply the resulting estimate by $`\pi`$ and integrate against the original marginal of $`D,Q_{-j}`$ for each fixed $t$. Summing over reports therefore gives
```math
 \mathbb E_G\,\mathrm{TV}(R_{Z\mid G},U)
       \le |\mathrm{range}(T)|\,2^{-M/2}.
```
This separate summation is where the report-dependent choice is paid for. Data processing gives
```math
 \mathbb E_G\,D_2(P_{Z\mid G}\Vert R_{Z\mid G})\le K,
```
where $`D_2`$ denotes ordinary relative entropy in bits. To replace the denominator by uniform, add the true expectation of $`\log_2(2^b R(Z\mid G))`$. At each $G$ its positive part is bounded pointwise by $`2^b\,\mathrm{TV}(R_{Z\mid G},U)/\ln 2`$. This proves (1).

## From the address to signed scores

Write $`p_*=(d)_{2k}/d^{2k}`$ for the distinct-hit probability, where $d$ now denotes the number of array vertices. It is bounded below by an absolute positive constant. Put $`L=\mathbb E_X|\mathbb E[S-A\mid X]|`$. The report estimate in r1875 used the absolute value **outside** the expectation and charged the first term of (1). Here, as $K$ tends to zero,
```math
 L\le \sqrt{2p_*(\ln 2)(K+\eta)}+O(K+\eta).                \qquad (2)
```
Indeed compare to the law with $G$ retained and the address drawn afresh. Orient $`S-A`$ by the sign of its true mean at $X$. This bounded variable has mean zero under the comparison and second moment at most $`p_*`$, by subtracting the conditional mean and using the distinct-hit probability for an independent address. Its absolute value is at most two. For positive $u$ at most one, Jensen applied to the exponential divided by the likelihood ratio gives
```math
 u L\le (K+\eta)\ln 2+p_*u^2/2+O(u^3).
```
Balance the first two terms. This uses the mean substitute, with no independent sign added to the variance.

For the actual score alone there is a bound also at constant bias. Write $`\sigma=\sqrt{k}/m`$, choose $`C_h`$ with $`\mathbb E A\ge-C_h\sigma`$ by the [fresh bound and transfer](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair), and let $`d_2(v)=1-H_2((1+v)/2)`$ using binary entropy. Then
```math
 K+\eta\ge
 p_* d_2\left(\frac{(-\mathbb E S-C_h\sigma)_+}{p_*}\right).          \qquad (3)
```
To see this, use the test $`-\lambda S-S^2\ln\cosh\lambda`$ for $`\lambda\ge0`$. Its exponential is exactly $`1-S\tanh\lambda`$ even on a failed hit. Under the comparison its log mean exponential is at most $`C_h\sigma\tanh\lambda`$. Under the true law the mean test is $`-\lambda\mathbb E S-p_*\ln\cosh\lambda`$. Use $`\tanh\lambda\le\lambda`$ and maximize, taking $`\tanh\lambda`$ equal to the displayed argument or passing to the endpoint by a limit.

A separation probability of at least $`1/2+\delta`$ on every promised genuine pair gives $`-\mathbb E S\ge2p_*\delta-O(m^{-4})`$ by the same transfer. Thus the sufficient large constant times $`\sigma`$ needs $`K=\Omega(k/m^2)`$. For $`\delta/\sigma\to\infty`$ up to perfect separation the lower bound is $`(1-o(1))p_*d_2(2\delta)`$. Neither statement limits how much a polynomial procedure can actually disclose.

## Same disclosure and opposite consequences

Grant the old solution and the layout for the attainment calculation only. With the true change $w$ in the array on a distinct hit, draw an ordinary mask $a$ at density
```math
                      1-v(-1)^{a\cdot w},\qquad 0\le v\le1
```
relative to uniform. Use uniform on misses and no correction. This is the [earlier tilted sampler](charging-the-information-revealed-before-the-printed-parity-is-chosen.md#actual-readers-and-the-two-different-constants) reduced to the array. It can be sampled by setting one changed bit to separate with probability $v$ and leaving the mask uniform otherwise. Its actual mean is $`-p_*v`$. For each fixed input the divergence to uniform is $`d_2(v)`$ on hits and zero otherwise. Thus $`K\le I(X;T\mid D,Q)\le p_*d_2(v)`$. This matches (3) to leading order for $`v/\sigma\to\infty`$.

It also matches (2) for vanishing inverse-polynomial $v$, including values below the public scale. The substituted mean vanishes unless both hits are distinct and the changes coincide, when it is $`-v`$ conditional on those addresses and generator data, averaged over the sampler. Indeed the support is fixed empty. Different roots have different diagonal group sums except on the [small failure event](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). Equal roots have probability $`m^{-2}`$ for an independent substitution. Hence $`L=(p_*+o(1))v`$ and $`K=(1+o(1))p_*v^2/(2\ln 2)`$.

Here is an exact failure of the converse even retaining the disclosure of the **whole address**. In fixed array coordinates let $U$ be the diagonal of a change vector. Every physical array change has zero entries on edges with both endpoints outside $U$, since neither underlying bit changed. Give each vertex $i$ a set of $`2k+1`$ disjoint edges with no edge given twice. One explicit choice on vertices modulo $d$ is
```math
             \{i-j,i+j\},\qquad 1\le j\le 2k+1 .
```
For large $k$, $`4(2k+1)\lt d`$. The endpoints are different and disjoint within each set. Equality between two edges gives equality of twice their centers modulo $d$, and the endpoints exclude centers half a circle apart.

Form a binary linear involution $B$ fixing the diagonal and adding $`U_i`$ to every edge given to $i$. If $`|U|=2k`$, choose a vertex of $U$. At least one of its edges lies entirely outside $U$. Hence $B$ sends the change to a vector that cannot be **any** physical change, including the original one. Report $`B^{\mathsf T}a`$ instead of $a$. This is a fixed bijection of the labels. Every information quantity in (1) stays identical, including the choice of bank and the posterior address entropy after relabeling. For each genuine or substitute distinct change $`w'`$ the mean sign now vanishes, by orthogonality of the characters with labels $w$ and $`Bw'`$. On a miss of the original tilt the report was already uniform. Both signs therefore have mean zero even before averaging the old solution or the generator. This tests the claimed information criterion directly. It poses no obstacle to a reader that can undo the relabeling.

## A public way to test the signed part

One can test a part of address dependence without learning posterior probabilities. We give details to separate a usable **signed** test from an information bound. Use the [aggregate-row challenge](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), now with two prints. For one fixed old source, optionally with the independent flips above, sample the surroundings $D$ and every bank except a predetermined $i$. Keep this data and the changed old clauses fixed. Independently fill bank $i$ twice and run the reader on the two resulting prints with independent tapes. Denote the reports by $`T_1,T_2`$. For the calculation put
```math
 \mu_t(z)=\Pr(T=t,Z=z)-2^{-b}\Pr(T=t).
```
Probabilities here vary only that bank and the tape. Use any publicly computable vectors $`v_t`$ of norm at most one with efficiently evaluable inner products. They may use all the fixed public data and must be the same functions of $t$ on both draws. Set them to zero unless $`j(t)=i`$.

Use the difference of the two bank matrices as a fresh uniform challenge matrix $P$. Given $P$, sample the first matrix uniformly and obtain the second by adding $P$. For proposed answer $y$ return
```math
                 {\bf1}_{y=0}\langle v_{T_1},v_{T_2}\rangle .
```
At the actual answer $`P(1,X)`$ the two aggregate addresses agree precisely when the indicator is one, since all offsets are shared. Against an independent uniform answer, the **signed** mean difference for this same procedure is exactly
```math
 \sum_z\left\|\sum_t\mu_t(z)v_t\right\|^2.                        \qquad (4)
```
Expand the inner products using independence of the two fills before revealing $P$. The subtracted term has multiplier $`2^{-b}`$. No hidden answer is needed to evaluate this score. In particular comparison for equality of reports reserving $i$ gives $`\sum_{t:j(t)=i}\sum_z\mu_t(z)^2`$. That can be very small. For the tilted sampler on $`a_0`$ array coordinates this last sum is at most $`2^{1-a_0}`$ since each report mass is at most that large and the squared distance of an address distribution from uniform is at most one.

The two **private** tapes here are independent, including any randomness used to decide a fallback. A common public tape or a shared random choice of the vector family must be frozen before the two draws and kept fixed through the subtraction. The law in $`\mu_t`$ is then conditional on that choice. In the supervisor's check, let a single uniform bit $z$ give report $`t=z\oplus C`$ with an independent fair bit $C$. Independent private draws give zero in (4) with $`v_t=(-1)^t`$. If the same coin is shared and fixed, the product is $`(-1)^{z+z'}`$, giving difference $`1/2`$. Averaging over that coin first in the report law would incorrectly give zero for this second experiment.

The address deficit in (1) bounds the sum over banks of the mean differences (4). In one slice put $`p_t=\Pr(T=t)`$ and $`u_t=\Pr(Z=\cdot\mid T=t)`$ for positive masses. Jensen applied to the vectors indexed by addresses gives
```math
 \sum_z\left\|\sum_t\mu_t(z)v_t\right\|^2
 \le\sum_{t:j(t)=i}p_t\|u_t-U\|_2^2
 \le(\ln 2)\sum_{t:j(t)=i}p_t D_2(u_t\Vert U).
```
Indeed the two signs of the discrepancy each contribute at most squared total variation. Grouping into those two events gives binary divergence in nats at least twice squared total variation by the second derivative bound of four. After integrating over the fixed data and summing over $i$, each report is counted only at its own index, giving $`(\ln 2)(b-H(Z\mid G))`$. This bound assumes the fixed data and hidden randomness of (1) match those of (4).

There is a choice of vectors paying only polynomial loss on the genuine sign contrast, even for corrected reports. Use coordinates indexed by correction support $J$, address $z$ and the two strings of values on $J$. Let $`B_0`$ count all these coordinates, polynomial in $m$ at fixed $h$. At its own support, a report puts in each such coordinate its signed test divided by $`\sqrt{B_0}`$, taking the proposed strings as the two evaluations on its correction sites. Compute the array change and distinctness from $z$ and the late data. Other coordinates are zero. The inner product needs only signed counts divided by $`B_0`$. This enumeration can also be done by drawing a coordinate uniformly, with arbitrarily small inverse-polynomial rounding error.

For each fixed support and address, the actual two strings are fixed independently of bank $i$ whenever that support reserves $i$. This is the private-chain property proved above. For fixed surroundings the contribution to the original contrast from reports reserving $i$ is
```math
                  c_i=\sum_{t:j(t)=i}\sum_z\mu_t(z)s_{G_t}(z),
```
where $`G_t`$ uses those surroundings and $X$. Pick in the sum of vectors in (4) the correct coordinate for each $`J,z`$, for analysis only. Cauchy–Schwarz gives $`c_i^2\le B_0^2`$ times (4), since at most $`B_0`$ coordinates were picked. Averaging the surroundings separately for each $i$, the sum of the mean contributions is exactly the genuine minus fresh contrast. Thus uniform $i$ yields a nonnegative difference at least the square of the original mean contrast divided by $`((h+1)B_0)^2`$. The same estimate holds first at each fixed old flip, so cancellation across those flips is unnecessary.

An inverse-polynomial lower bound on (4) for every unique source for one uniform polynomial procedure would suffice by the cited challenge, list verification and isolation. For example the conditional matrix oracle above uses one uniformly filled first bank for each query, then recompiles both prints. When old flips are used, unflip the decoded word before checking the source. This calculation supplies no such procedure. The informative tilted sampler needs the old solution, while the invertible modification shows precisely why disclosure alone need not align with the tested vectors.

## Verification and limits

Signed archive `6a7003f79` passed the [finite posterior estimate](../lean/IndependentRowsAfterTheReport.lean) and the [signed comparison](../experiments/matching_the_report_cost_with_a_fair_cut.py). Lean 4.19 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound` for `ReservedRows.posterior`. It checks the weighted orthogonality estimate once the fixed slice bounds hold. The generator, information inequalities, involution and two-print reduction are written arguments.

The comparison uses the [earlier signed layout](the-time-of-the-first-answer-on-an-old-product.md) with six independent old flips and ten changed coefficients including the constant in one private chain. It checked 65,536 combinations on 1,236,892 physical sites and 5,118,749 clauses, including both endpoint readings. Only a single measured bit is varied via this row. This finite test compares to an independent full five-bit address for its contrast. It does not instantiate the asymptotic bank entropy estimate.

* The eight distinct physical diagonal changes among 32 addresses all have weight four. For strength $`1/2`$ the genuine tilt on the eight diagonal positions has mean $`-1/2`$, the full substitute has mean $`-1/16`$, and their difference in magnitude is $`7/16`$.
* Rotating the final three coordinates in the character labels gave a bijection on the masks by transposition. Exact summation over all 256 masks and every ordered pair of changes gave zero for every resulting mean. The original report information given the varying coefficients was about $`0.164360756`$ bits. About $`0.071467292`$ bits were already present without the coefficients, leaving $`0.092893464`$ bits of dependence. All three numbers are unchanged by the rotation.
* A separate fair control reads only the mod-two inner product of the six flips and their six coefficient changes and uses its sign to tilt one fixed diagonal position. Every weight-four change still tests fair. With strength $u$, dependence equals $`(1-2/64)d_2(u)+d_2(u/64)`$ since the conditional mean sign is zero except on the all-zero side of either six-bit input. Bisection at about $`0.360455542`$ matched the preceding dependence to within $`2\cdot10^{-14}`$ bits numerically. The entropy evaluations use floating point. The bijection needs no numerical matching.

For a direct finite consequence of (4), hold the old input fixed and vary the indicated row twice. Challenge only its one varying address bit. The two possible changes $`d_0,d_1`$ are distinct because mask 22 distinguishes that bit in the [layout check](../experiments/asking_for_a_product_row_before_and_after_the_first_reply.py). Let $`\chi_d(a)=(-1)^{a\cdot d}`$. The two discrepancy rows on reports are opposite and the first is
```math
                -\frac{\chi_{d_0}(a)-\chi_{d_1}(a)}{8\cdot256}.
```
Thus equality of reports gives $`1/4096`$ by summing their squares. Using the eight characters of the distinct physical changes as coordinates, normalized by $`\sqrt8`$, gives $`1/128`$ by orthogonality. After rotating the mask, equality still gives $`1/4096`$ but the same eight coordinates give exactly zero. This calculation uses a fresh one-bit comparison for the two-print challenge, distinct from the five-bit substitute above.

```sh
python3 -B experiments/matching_the_report_cost_with_a_fair_cut.py
lean --trust=0 -DwarningAsError=true lean/IndependentRowsAfterTheReport.lean
```
