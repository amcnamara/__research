# When a reloaded quantum walk selects a classical SAT word

[One long power](a-long-walk-on-overlapping-signed-pairs-with-no-perfect-phase-label.md) reaches limiting passage one half with a public phase on overlapping pairs. The unused phase sites permit a classical contraction of this output.

**One step per fresh load has a direct classical comparison on every signed row.** A balanced controlled step followed by readout of both branches has exactly the site probabilities of a lazy classical scan. Even with a controller that keeps quantum memory and chooses when to move, a classical path can match inverse-polynomial native success up to a polynomial factor at a fixed number of temperature switches. This remains true through logarithmically many extra coherent steps between reloads.

Two coherent steps can already beat the simplest comparison, which holds half the time and otherwise advances twice. They lose to always taking two ordinary lazy steps on the two numbered controls. An additional phase marking the passing set gives a different test. On a compressed instance it almost attains the general factor of five for two steps at the actual verifier, starting at probability below $`10^{-120}`$. It gives no efficient witness search.

## Access, clock and earlier formulas

Use the full signed random-site kernel of [the fixed-walk test](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md#the-symmetry-of-the-complete-experiment), without conditioning on an active subset. Let $B$ choose a site uniformly and redraw that bit conditionally. Let $`P=(I+B)/2`$ and let $`\pi`$ be the positive Gibbs law at the current weight. Both matrices act on functions and are reversible for $`\pi`$. Write $T$ for the fresh row load of $P$, $S$ for arc reversal and $`U=S(2TT^\dagger-I)`$. The system starts with the actual [hot preparation](surviving-signed-sockets-at-the-last-noisy-sat-cell.md) when applying the result to the noisy construction. We use its classical site sampler as the comparison start.

A block loads a fresh row, applies a controlled integer power of $U$, and releases the row work before the next load. We count all powers by their lengths. The site can stay coherent between blocks. The controller can store arbitrary quantum work, use the public input, hold instead of advancing and choose later tests from control records. A release can discard the work, read it, or retain it in memory for later control. Unloading is allowed. The next walk must receive fresh row work. Between blocks there is no extra operation changing site values. Work operations diagonal in the site basis preserve the site probabilities and can be granted. Measurements used to claim success must pay the probability of *all* their required outcomes. The final word is the site readout, with pivot optimization and the [original private completion](sat-loss-at-five-row-private-junctions.md). We can include both orientations in the terminal indicator if the comparison tests both.

[Ortega and Martin-Delgado, Theorem 1, equation 19](https://arxiv.org/pdf/2303.18202v2#page=5) give the one-step classical transition with a measured starting node and a reset to its proxy, in their [published semiclassical walk](https://doi.org/10.1016/j.physa.2023.129021). Grant also [Apers and Sarlette, Proposition 1](https://arxiv.org/pdf/1804.02321v2#page=6) for the projected Chebyshev power. The projected matrix describes the component that returns clean. We need the total site law, including other work outcomes and histories starting on entangled inputs.

## One step, all outcomes

Let $`p_0(x),p_1(x)`$ be the subnormalized site marginals in the disabled and enabled control spaces before the block. A control of the identity versus $U$ gives total site law

```math
 p'=p_0+P^\top p_1. \qquad (1)
```

Indeed the enabled input is loaded and swapped. At a given output site the arc label still distinguishes all source sites. Tracing the work gives the stated weighted sum, regardless of the off-diagonal input entries. Tracing the orthogonal control spaces drops their cross terms. Changing control basis, measuring a sign and summing its outcomes gives the same result. These traces compute the present site probabilities. The controller need not physically lose its memory. A step with $`U^{-1}`$ gives the same site law because the final row reflection acts within each output site.

In a balanced test with a fresh plus control $`p_0=p_1=p/2`$. At arbitrary prescribed temperatures and with one such test per step, ordinary draws with updates $`(I+P)/2`$ reproduce the unselected final law. This holds even if sign and work measurement records are available. Keeping only selected branches can only reduce the joint mass at a fixed final event, by completing the other branches under the same schedule. One may also stop at a verified hit and charge the sum of the ordinary prefix probabilities. Arbitrary adaptive enabling requires the clock comparison below.

## The first coherent pair

Purify the incoming site state as $`\sum_x\sqrt{\pi_x}|x\rangle f(x)`$, with vector-valued $f$ and arbitrary total squared norm. After loading, express each arc amplitude relative to $`\sqrt{\pi_x P_{xy}}`$. Reversibility cancels this normalization under $S$. After one step the relative vector at $`(x,y)`$ is $`f(y)`$, and after two it is $`2(Pf)(y)-f(x)`$. Therefore

```math
 \frac{p'_2(x)}{\pi_x}=\sum_y P_{xy}\|2(Pf)(y)-f(x)\|^2 .
```

Separate the mandatory hold in $P$. Its relative vector is $`(Bf)(x)`$. On the remaining half use $`\|2a-b\|^2\le6\|a\|^2+3\|b\|^2`$, whose slack is $`2\|a+b\|^2`$, and Jensen on $`Pf`$. Reversibility now gives a pointwise bound on the unnormalized law

```math
 p'_2 \le (\tfrac12 B+3BP+\tfrac32 I)^\top p. \qquad (2)
```

The right side is **five times** a classical random number of at most two ordinary updates by $B$. The balanced hold-or-two control costs only three after adding the disabled half. Projection onto clean work, success flags or further requirements cannot increase the total event mass. [Lean 4.19](../lean/ReloadedScan.lean) at `49f426009` verifies the square, one-step and two-step scalar estimates, applied componentwise to real and imaginary parts, and the backward inequality for arbitrary splitting of the input. All four reports under `lean --trust=0 lean/ReloadedScan.lean` with mathlib use only `propext`, `Classical.choice` and `Quot.sound`.

### Longer powers

Put $`Q_0=0,Q_1=1`$ and $`Q_{t+1}(z)=(1+z)Q_t(z)-Q_{t-1}(z)`$. The relative arc vector for $`t\ge1`$ is

```math
 (Q_t(B)f)(y)-(Q_{t-1}(B)f)(x).
```

This follows by reflecting about the conditional row mean and reversing. Write $`|Q|`$ for the polynomial of absolute coefficients and $`\ell(Q)=|Q|(1)`$. A linear combination of vectors with coefficients $`c_i`$ has squared norm at most $`(\sum_i |c_i|)\sum_i |c_i|\|v_i\|^2`$. Apply this and Jensen to the conditional powers. On the mandatory hold, first combine the two polynomials. On the other half average over $y$ by $B$. This gives $`p'_t\le H_t(B)^\top p`$, where

```math
 2H_t(z)=\ell(Q_t-Q_{t-1})|Q_t-Q_{t-1}|(z)
 +(\ell(Q_t)+\ell(Q_{t-1}))\left(z|Q_t|(z)+|Q_{t-1}|(z)\right).
```

These are polynomials with nonnegative coefficients of degree at most $t$. The prices $`H_t(1)`$ begin $`1,5,17,53,169`$. They are at most $`9^{t-1}`$ since the sum of adjacent coefficient norms increases by at most a factor three. For inverse powers, conjugate by the row reflection, which fixes the load and preserves the final site marginals. This account treats a coherent power as one block. Factoring it into separate reloads would lose the interference being tested.

## Paying for the controller

Allow a classical record of temperature changes and the spent clock. At a block the controller may split the incoming density between hold and advance or coherently control a prescribed power. Within a block its temperature and maximum length are prescribed by the recorded history. The controller may keep entanglement across blocks. We charge the prescribed power even when it is coherently disabled. Alternatively an orthogonal choice among several lengths with the same charge can be bounded by summing their separate site marginals. Use a classical history for varying the charges. A schedule in coherent superposition with no such records has no automatic switch-count guarantee.

Suppose at most $`T_0`$ walk steps are used in total, with at most $s$ changes among $q$ public temperatures. Bound the product of the block prices on every history by $C$. We can take $`C=9^r`$ for $r$ extra coherent steps, counting $`t-1`$ per nonzero block. There is no factor for an arbitrary number of one-step holds or for retaining the outcomes.

To prove the comparison, divide the subnormalized site masses by the prices paid to date. At each recorded history distribute the mass at each site between hold and advance as in (1). The enabled part, after division by the new price, is dominated by the classical mixture of powers $`H_t(B)/H_t(1)`$. A disabled part costs at most its original mass. Retain or discard the available mass and split among later outcome records in the actual proportions at each output site. This describes a classical controlled **subprobability** process dominating the scaled output. Equivalently test backwards against nonnegative continuation functions, majorizing each hold and advance by the same continuation envelope. This is the use of `ReloadedScan.charge`. The hypothetical proportions can depend on hidden amplitudes. We never need to compute them.

Every trajectory of this process takes at most $`T_0`$ ordinary moves. For a prescribed sequence of temperature labels and segment lengths, dropping all decisions that restricted the path leaves the ordinary product of the transition probabilities along its moves. More explicitly, pre-sample one independent stream of transition coins per segment and move number. On a run using those labels and lengths the site is exactly the endpoint of the ordinary path with that fixed description. Additional controller choices and killing can only remove possibilities. Thus the true joint passing probability is at most

```math
 C\sum_{\text{descriptions }d} \Pr[\text{ordinary path }d\text{ passes}]. \qquad (3)
```

A move means a draw by $B$, including any chance of returning the current site word. For $`j\le s+1`$ segments there are at most $`q^j(T_0+1)^j`$ descriptions. They may include zero lengths. The classical procedure simply runs each listed path from a fresh hot draw and tests the literal input. At one temperature it can inspect every prefix of a single path. For a fixed switch count and polynomial-size menu it loses at most a polynomial factor in probability when $`r=O(\log T_0)`$. A logarithmic number of switch times with no further restrictions gives a quasipolynomial enumeration by this argument. Prescribed schedules of balanced one-step tests already have the exact comparison at any mesh length by (1).

On the genuine grid, the prior hot sampler and each update have bounded polynomial cost on both promises. Finite clocks bound all descriptions and all powers. Use enough precision to make the summed transition and initialization errors smaller than the desired inverse-polynomial probability after (3), and include the prior typical-input exceptions separately. Actual verification is a polynomial final check. This transfers any inverse-polynomial witness guarantee in this regime to ordinary randomized computation with the same domain and typicality premises. No such guarantee for every YES input has been proved.

## What the real score distinguishes

[The two printed experiments](../experiments/fresh_walk_work_and_classical_native_sat_passage.py) at `7cb0a4a0b` reuse the [exact pass counts](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md#what-the-rejected-outcome-measures) on 38,760 and 51,000 clauses. Both have the same two mask types. Start at the hot weight, step at the adjacent cold weight and use a balanced control. For each sign, compute the full squared arc norm, then the squared norm of the projection onto the loaded row and subtract for the other work outcome. All four outcomes contribute. The dephased comparison uses the same site probabilities. In each character block use exact rational arithmetic for dephasing. For the positive start enclose the four initial square roots to $`2^{-512}`$. Each initial ratio is less than two and the absolute row coefficients sum to at most one. For one or two steps, absolute error on any reported joint mass from these roots is below $`64\cdot2^{-512}`$ by expanding the squared norms.

Write $`p_Q`$ for passage after the balanced two-step test. In the measured orientation at 31 reversed copies, the following differences in **unconditional** passage probability hold on both layouts.

| Comparison subtracted from the quantum test | Difference |
| --- | ---: |
| Stop at the hot start | $`2.38083832\cdot10^{-19}`$ |
| Hold or take two lazy steps, fair choice | $`1.19005784\cdot10^{-19}`$ |
| Always take two lazy steps | $`-7.22642086\cdot10^{-23}`$ |
| One ordinary update without the extra hold | $`-5.38868386\cdot10^{-20}`$ |

Here $`p_Q`$ itself is about .47318779. Dephasing changes the second difference to $`-8.47273834\cdot10^{-17}`$. At zero damage the coherent second difference is about $`6.05\cdot10^{-118}`$, again below the gain from always taking two lazy steps. These tiny differences concern ideal probabilities. Resolving them by sampling would be expensive, and claiming them for an implemented circuit would require a correspondingly smaller total error. The [public parity reader](writing-a-public-sat-word-after-a-rejected-local-walk-test.md#a-finite-clock-check-on-the-two-printers) already attains zero loss.

## Testing the factor five at the native cutoff

This last test adds a **phase on the accepting set** before the two steps. The counted input is the real 30-row bank format with the original private printers. It is a compressed finite calibration outside the perfect-word promise, with repeated scopes and a different degree. Use 60 sites and all $`\binom{60}2`$ choices of a pair in the first two slots, filling the rest in a fixed order. For each such choice and every even sign mask $v$, include $`24-(-1)^{v_1+v_2}`$ pivots with that literal mask. This gives $`P_*=24\binom{60}2\,2^{59}`$ pivots. Every signed pattern has a complement mate.

Use the [Fourier expression for optimized pivot cost](the-signed-fourier-price-of-the-complete-pivot-loss.md). For an exterior of weight $k$ the first two literal bits differ from the mask on exactly the chosen exterior coordinates. The full literal vector has parity $`j=k\bmod2`$. Let $`\mu_j`$ be the uniform parity-conditioned cost and $`c_j`$ its signed mean against the first-pair parity character. Averaging over the first pair gives exact loss per pivot

```math
 \mu_j-\frac{c_j}{24}\left(1-\frac{2k(60-k)}{1770}\right).
```

[The exact counting script](../experiments/two_reloaded_walk_calls_at_a_signed_native_threshold.py) at `bec1b66c9` convolves the other 14 and 15 pairs and tests all weights. At zero it gives $`2.8123641854`$, while the least interior value is $`2.8126812575`$, at weight one or 59. The strict $`45/16`$ rule accepts exactly the two constants. Their literal loss is positive. No expanded file with this many clauses was generated.

The 63 selected rows all request odd site parity, with no pruning. Use the stationary hot state and the walk at the same weight $w$. For $d$ reversed targets, put $`a=1/(1+w^{63-2d})`$. The hot preparation here needs just one biased parity and 59 uniform bits. All stationary blind schedules at this weight give the same pass probability $`(1-a)/2^{58}`$. The extra phase uses a reversible verification and uncomputation, costing polynomial time in the explicit input size. In this example the two constant words are already obvious classical answers.

At a passing word, the relative input amplitude is minus one and all neighbors have plus one. The ordinary kernel moves away with probability $a$. From a neighbor the ordinary probability of moving back to that specific word is $`(1-a)/60`$. Thus after two coherent steps, with every released work outcome counted, the multiplier on the true passing probability is

```math
 (1-a/2)(2a-1)^2+\frac a2\left(3-\frac{2(1-a)}{60}\right)^2 .
```

At the hot weight without damage the deficit from five is less than $`10^{-100}`$, and the balanced multiplier is the average of this number and one. The starting probability is only $`4.56496\cdot10^{-121}`$. Dephasing makes the enabled multiplier about $`2.50833`$. The original cap and weight are fixed, so this is a finite near-equality. The same formula tends to five if the weight tends to zero. Removing the marking phase from the coherent stationary start gives multiplier one.

A clean archive also checked 2,700 finite matrix inequalities through ten powers, 84 controller splits with memory, all previous 61-site sector counts, and the four Lean statements at trust zero with standard axioms only. Arbitrary coherent lengths, repeated interference across many reloads with larger price, and unrestricted feedback on a growing temperature menu remain open.
