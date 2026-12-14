# Exact sign balance and the fixed false count on the regular SAT reduction

There is a one-sided randomized polynomial-time reduction from SAT to connected signed ternary clauses with 15 positive and 15 negative occurrences per pivot and **1,785,660 occurrences of each sign per exterior variable**. Each pivot uses sixty distinct exterior variables. The old incidence girth is $`\Omega(\log(s+2))`$ for $s$ clauses. On YES every output has a perfect word with fewer than $`2^{-50}s`$ even literal triples, all on inactive pivot sides. On NO, with probability at least $13/16$, every word loses more than $`(3/32+9.9\cdot10^{-13})s`$. Either original microscopic printer can follow the reduction. Its best private completion has exactly the old loss.

The degree $D=3,571,320$ improves the signed-quota reduction's 29,236,594. The extra information is an identity on every word in every matching. Exactly half of the exterior literal occurrences are false. A separate one-variable estimate at $D=6,614,624$ proves existence of a far signing even on an arbitrary prescribed layout. [Earlier regular reduction and switches](a-regular-exterior-shore-in-the-randomized-balanced-gap-reduction.md) · [Microscopic loss identity](local-degree-transfer-for-five-row-source-loss.md)

## Complement whole stars, then match signed sockets

Use the complete 15+15 star printer before the high-girth lifts. Order its exterior positions by bank, row and end of the pair. For each fixed $`\eta>0`$, on NO the empirical signed 60-bit word for **every** exterior assignment is within $`\eta/2`$ in total variation of fair independent bits. On YES the coherent word makes the exterior pair opposite whenever its pivot literal is false. The relative integer weights in the honest parity estimate give fewer than $`2^{-50}s`$ even rows simultaneously. Both estimates allow arbitrarily small fixed inner errors, collision fractions and relative rounding errors. The TV argument uses equal weights on the row-complement partners at each inner pivot, which the relative rounding preserves. [Whole-word theorem and printer](the-whole-signed-exterior-word-in-a-pivot-star.md) · [Relative weights and the honest parity count](almost-odd-honest-words-and-interpolation-on-the-balanced-shore.md)

If there are several components, repeat every star $`H=\lceil 2/\eta\rceil`$ times on the same exterior names with fresh pivots. Join neighboring components of a chain by one pure star each. Its first two rows meet one old exterior apiece, one from either component. Every row has its own other fresh exterior. The connector mass is below $1/H$, and all its rows can be made odd while keeping the old bits fixed. At each active connector row this makes the exterior truths opposite. The NO total variation is at most $`\eta`$.

Pair every resulting star with a second star on exactly the same exterior names, reversing **both exterior signs in all thirty rows**, and using a new pivot with the same honest bit. An active pair stays opposite. An inactive row already passes on its pivot. The even indicators are identical on the two copies. On NO the new empirical law is the average of the old one and its bitwise complement, both within $`\eta`$ of uniform. Every exterior type now has equally many positive and negative occurrences.

Make $L$ copies of the paired source, with $L$ a multiple of the even degree $D$. If type $v$ has $`d_v`$ positions in the source, introduce $`Ld_v/D`$ clones. Give each clone $D/2$ sockets of each sign. Independently match the positive and negative occurrence groups at each $v$ to their sockets by uniform bijections. There are $P$ new stars and $60P/D$ exterior bits. Every coherent old assignment repeats all its signed literal truths and parity exceptions under the matchings and under every subsequent same-signed-type switch.

## Condition the independent law at its mode

Fix an arbitrary clone word. In a signed group $g$ let $`S_g`$ be its size and $`k_g`$ its number of false sockets. Its false indicators have the law of $`S_g`$ independent Bernoulli variables of mean $`k_g/S_g`$, conditioned on exactly $`k_g`$ successes. That integer is a binomial mode, so the conditioning probability is at least $`1/(1+S_g)`$, including the two deterministic endpoints. The groups are independent. For $G$ nonempty signed types the inverse of the joint conditioning probability is at most $(1+60P)^G$. Here $G$ depends only on the base, before the $L$ repetitions.

Write $`F_e`$ for the smaller of the two critical counts at star $e$, and $`K_e`$ for its number of false exterior literals. Under the conditional law $`\sum_e(K_e-30)=0`$ identically, because each clone has equal counts of its two signs for either bit value. Under the unconditioned law the stars are independent. At a single star the exterior positions are distinct types. The bit marginal at either sign of type $v$ is the **same** unweighted fraction of its clones set to one. Hence its law also results from one independently biased base assignment. Averaging this product assignment over the base TV guarantee and applying arithmetic-geometric mean gives, for $`0\lt z\le1`$, $`u\ge1`$,
```math
 \prod_e {\mathbb E}_{\rm ind}\, z^{F_e}u^{K_e-30}
 \ \le\ \big[M(z,u)+\eta u^{30}\big]^P .
```
Indeed the score ranges from zero to at most $`u^{30}`$. Here $M$ is its expectation under sixty independent fair bits. If the banks contain $c,d$ doubly false pairs, each remaining pair has one zero-false state and two one-false states. Thus
```math
 M(z,u)=4^{-30}\sum_{c,d=0}^{15}\binom{15}{c}\binom{15}{d}
 z^{\min(c,d)}u^{2(c+d)-30}(1+2u)^{30-c-d}.
```
On the fixed-count event the extra count factor cancels. Markov's inequality and a union over all exterior words now bound the probability of an optimized loss at most $30Pb$ by
```math
 (1+60P)^G\exp\{-P[30b\log z-\log(M(z,u)+\eta u^{30})-60\log(2)/D]\}.
```
This covers choices of the word made after reading the complete matching. Each of its private pivot choices has already been optimized.

Take $`b=3/32+10^{-12}`$ and $`\eta=\tau=2^{-48}`$, with $`\tau`$ the repair budget. The rational tilts in the checker are $z=0.994972537353826466283963$ and $u=1.001150902242120987965758$. The bracket is between $`5.00\cdot10^{-12}`$ and $`5.01\cdot10^{-12}`$. Choose $L$ by the preceding regular-lift size tests, also requiring this lower bound times $P$ to exceed $`4+G\lceil\log_2(2+60P)\rceil`$. For base size $`P_0`$, $`G\le60P_0`$ and $`P=P_0L`$. This extra test is polynomial at fixed parameters. The loss tail is below $1/16$.

Cap the fair-bit shuffle as in the signed-quota reduction. Its failure probability is at most $1/16$. Its short-cycle test has failure probability at most $1/16$ under the ideal matching. Remove short cycles and join components with fewer than $`2\tau P`$ same-signed-type switches altogether. Each switch moves opposite truth changes at two positions of the same sign for a fixed clone word, costing at most one optimized failure. The normalized loss decreases by at most $`\tau/15`$. The published size and girth proof applies because every nonempty signed group has at least $L$ positions; every clone uses both signs. A short-cycle or shuffle failure returns the following fixed perfect output. The total NO failure probability is at most $3/16$. A finite fallback contributes only a constant to the girth bound. [Signed repair proof and one-sided probability](a-regular-exterior-shore-in-the-randomized-balanced-gap-reduction.md#match-positive-and-negative-occurrences-separately)

For the fallback take two copies of $`\mathbb Z_n`$, $`n=30\lceil D/30\rceil`$. For offset $`t=0,\ldots,D-1`$ use pairs $(j-t,j)$ and group consecutive blocks of thirty heads $j$ at fresh pivots. Use exterior negation bits $`t\bmod2,(j+t)\bmod2`$ and pivot negation $`1\oplus(j\bmod2)`$. The all-zero word is odd in every row. Each exterior sign occurs $D/2$ times, every pivot bank has fifteen rows, and the pairs are distinct. The first two offsets connect the two shores.

## The degree certified by the two tilts

At $b=3/32$, zero error and no repair cost, the optimized bracket before word entropy is $`0.0000116452318058\ldots`$. The critical real degree is $`3,571,318.4183\ldots`$. To certify its first even integer, use concavity in $`(\log z,\log u)`$. At the rational tilts the two gradient errors are below $`10^{-20}`$. Any nonnegative Chernoff objective with $`z\le1`$ has $`\log z\ge-16`$ and $`|\log u|<10`$. To see this, lower-bound $M$ separately by one fair atom with $(F,K)=(0,30),(0,0),(15,60)$, each of probability at least $`2^{-60}`$. The tangent upper bound with these coordinate widths rules out $D-2$, even allowing either sign of $`\log u`$. This locates the boundary of this estimate. Other reductions could work at smaller degrees.

Write $`\mu={\mathbb E}F/30`$. For a target $`\mu-\epsilon`$, the fair variance of $K$ is 15 and $`\mathop{\mathrm{Cov}}\nolimits(F,K)=3.42437872325\ldots`$. Minimizing the quadratic term of $`\log M`$ over the count tilt gives
```math
 V_* = \mathop{\mathrm{Var}}\nolimits(F)-\mathop{\mathrm{Cov}}\nolimits(F,K)^2/15
      =0.91626147007\ldots .
```
Specifically take $`\log z=-30\epsilon/V_*+O(\epsilon^2)`$ and $`\log u=-\log z\,\mathop{\mathrm{Cov}}\nolimits(F,K)/15`$. The finite support bounds the third-order remainder. Taking rational approximations, base and repair errors $`o(\epsilon^2)`$, and a vanishing positive slack larger than the relative Taylor error gives
```math
 \limsup_{\epsilon\downarrow0} D\epsilon^2\le
 120\log(2)V_*/900=0.08468054061\ldots .
```
The cross-row Gaussian all-signing constructor gives the current necessary coefficient $`0.0319349212\ldots`$ on growing-girth layouts. [Constructive degree and asymptotic comparison](gaussian-waves-between-different-rows-of-the-balanced-pivot.md)

## A far signing on a prescribed layout

Keep **every** existing scope and pivot sign of any proper 15+15 layout with sixty distinct exteriors at each star and exact exterior degree $D$. Independently at each exterior site, choose exactly $D/2$ occurrences to negate uniformly. For any fixed exterior word the false indicators at a site are a uniformly random fixed-size subset. They are negatively associated, and independent unions preserve that property. For $`0\lt z<1`$ the positive function $`z^{F_e}`$ is coordinatewise decreasing. Negative association applies also to two decreasing functions by changing both signs. Its product bound follows by induction on disjoint star position sets, since products of positive decreasing functions stay decreasing. At each star the indicators are independent fair bits. Therefore
```math
 \Pr\{\exists x:\textstyle\sum_eF_e(x)\le30Pb\}
 \le\exp\{-P[30b\log z-\log M(z,1)-60\log(2)/D]\}.
```
This use of negative association has no factor for the number of exterior sites. The same argument works with bias in signed socket groups in the paired reduction, adding $`\eta(1-z^{15})`$ to $M(z,1)$. [Joag-Dev and Proschan, *Annals of Statistics* (1983), negative association and sampling without replacement](https://doi.org/10.1214/aos/1176346079)

At $z=0.997281691587$, $D=6,614,624$ and $`b=3/32+10^{-12}`$ its bracket exceeds $`10^{-12}`$, even with the stated TV error. The rational derivative and tangent checks rule out $D-2$ for this one-tilt calculation at $b=3/32$. At degree $29,236,594$ the simpler $z=511/512$ already gives a far loss above $0.0938s$ with exponent above $`1.43\cdot10^{-6}P`$. The lower degree $3,571,320$ uses the number of signed groups **before** replication in the complete reduction. The same conditioning price on a fixed arbitrary layout would involve all its exterior sites.

A uniform polynomial-time quantum algorithm returning a strictly passing word with bounded error on every reduced YES would put SAT in BQP by the one-sided reduction and direct score verification. This would yield $P=NP$ under $`P=\mathrm{BQP}`$. Supplying such an algorithm remains open.

The finite checker verifies both neighboring even degree inequalities by rational series, all 256 signed placements and 256 clone words of a four-site test, 144 strict negative-association inequalities, the conditioning price, 1,680 coherent ordinary rows with 48 inactive exceptions, and 3,480 fixed fallback rows. The large degree is certified by the inequalities. [Constructor and rates](../experiments/exact_exterior_sign_balance_on_the_complete_pivot_reduction.py) · [Finite tests and exact endpoint certificates](../experiments/check_exact_exterior_sign_balance_on_the_complete_pivot_reduction.py)
