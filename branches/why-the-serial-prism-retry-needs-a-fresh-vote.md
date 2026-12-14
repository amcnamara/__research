# Why the serial prism retry needs a fresh vote

The [noisy decision transfer](exact-merged-prism-pairs-from-fresh-noisy-viability-bits.md) is exact on its stated independent, same-input calls. I checked the proposal weights at both signs, including the empty activated sector. Reusing even the ordinary majority across retries can break exactness, despite taking fresh votes throughout every rare scan. This is a limitation of that modification to the algorithm.

## Law of one attempt

Grant the parent's recovered groups, the paid positive scan and the independent linear coin factory. Keep the same received input throughout. Write $T=1+W$ for the default plus the surviving primary words. A correct positive guess starts with the constant words and an advance, then subtracts that advance from the first live group. Every added weight $w$ changes the chance of continuing by the factor $`(t+\lambda)/(t+w+\lambda)`$ at running total $t$. The initial chance is $`1/(t+\lambda)`$. A wrong positive guess has no live groups and retains its advance. A negative guess ignores the groups. Thus the correct guess has unmarked probability $`p=1/(T+\lambda)`$ and the wrong guess has probability $x$ given by the same formula with its own final total. Here $`\lambda=2^{-H}`$ when the default is the only known primary unit, and $`\lambda=0`$ when a retained constant pays the reserve.

Let $`\rho`$ denote the error after the 29 fresh votes and $u$ the error of the subsequent strict majority of $2d$ such answers. A tie hurts a true positive only. At a wrong transcript with $j$ errors the uniform proposal and the $d$ scaled matches contribute

```math
 4^{-d}(8\rho)^d \rho^{j-d}(1-\rho)^{2d-j}
 = 2^d\rho^j(1-\rho)^{2d-j}.
```

Every wrong transcript has $`j\ge d`$. Their sum is $V=2^d u$, where $`u\le 4^d\rho^d\le 8^{-d}`$ since $`\rho\le1/32`$. The scale-eight factory only sees probabilities at most $1/4$ after scaling. It receives the correctly oriented error coin after the rare scan has identified the truth.

Put $`\beta=2^{-n}`$, $`z=2^{-n-2-H}`$ and $d=2n+2+H$. Conditional on the wrong-guess draw being unmarked, the rare tilt removes probability $`p z(W+\lambda)`$ from label zero. Otherwise it adds $pz$ from the spare label. Averaging those two changes gives $z(p-x)$. The rare arm invokes this tilt with probability $`(1-\beta)V`$. Hence the corrections per attempt to the unmarked probability are

```math
 (1-\beta)u(x-p)
 \quad\text{and}\quad
 \beta(1-\beta)Vz(p-x).
```

These cancel exactly. This step needs the same error law in the ordinary arm and in the independent transcript trials. [The parent Lean check](../lean/NoisyMergedPrism.lean) certifies the arithmetic conditional on these probabilities.

## Return weights including the thermal proposal

Keep $U=a2^v$ lifts per unit, $2^f$ logical seeds, $R=2N+31$ and $`q=(524643/2^{27})^R`$. In an attempt with unmarked chance $y$, multiply all masses by $a+1$. For the hot arm the chance per gap-$`j`$ seed after requiring unmarked, before any special discard, contributes a coefficient of $y$ equal to

```math
 2^{-(7R+v-f)} (524643/2^{20})^R 2^{-f}q^{j-1}
 =2^{-v}q^j.
```

Only positive gaps enter. For the designated marked seed at gap $g$, subtract $`2^{-v}U\lambda`$ by the implemented debit. Its first comparison succeeds with probability $`a/2^{\lceil\log_2 a\rceil}`$ and the rest with probability $`(2^{19}/524643)^{Rg}`$, giving exactly $`U\lambda/q^g`$ when the reserve is present. Let $`b_0,b_1`$ be the resulting hot coefficients by XOR and $`B=b_0+b_1`$. These coefficients are nonnegative. The charged seed retains positive mass since $`q^g>2^{-8Rg}`$.

The masses returned in one attempt are $`ay+b_0y`$ and $`a(1-y)+b_1y`$. At $y=p$, multiplying both by $2^v/p$ gives $U$ and $UW$ plus the respective original hot sums. In particular the extra $`U\lambda`$ on the second side cancels the debit exactly. Fresh restarts divide these two masses by their sum. A fresh fair first name completes the required pair given the XOR.

## A failure that survives arbitrarily small noise

Suppose the ordinary majority is drawn once and cached across retries, while all other randomness, including every scaled transcript, remains fresh. Let $`y_0,y_1`$ be the per-attempt unmarked probabilities conditional on a correct or incorrect cached result. Their difference is $`(1-\beta)(p-x)`$ and their average with weights $1-u,u$ is $p$. Given a cached result the eventual marked probability is

```math
 F(y)=1-\frac{(a+b_0)y}{a+By}.
```

Direct subtraction gives

```math
 (1-u)F(y_0)+uF(y_1)-F(p)
 =\frac{a(a+b_0)B u(1-u)(y_0-y_1)^2}
 {(a+B y_0)(a+B y_1)(a+B p)}.
```

This is strictly positive whenever the error is nontrivial, the guesses differ in law, $`\beta<1`$ and the hot arm has positive mass. No statistical test for such a small discrepancy is required. Fresh identical inputs do not justify caching a random answer.

## Cost and checks

The rare scan costs $2^n$ times a polynomial and has probability $`\beta`$. The failed ordinary advance incurs at most that scan cost with probability at most $`8^{-d}`$. A correct advance uses the original harmonic bound because the added reserve only reduces continuation. A rejection ticket tries fewer than two proposals on average for $`T\ge1`$. Each ordinary vote stage costs $58d$ base calls. A rare transcript uses at most $2d$ matching tests, each with bounded mean trial cost at the fixed factory gap. Fresh uniform indices by rejection require linear expected bits in the index length. The reserve and transcript consume at most polynomially many bits per proposal, with $H=O(N)$ at the registered bounded gap and $d=O(n+N)$. The explicit hot powers admit sequential thinning in polynomial work and use no exponential table. Acceptance per attempt is at least $a/(a+1)$. Each fresh attempt's expected work is paid only when reached, so the total is at most $(a+1)/a$ times the mean one-attempt cost, even if acceptance and work are correlated in the same attempt.

The [independent checker](../experiments/check_fresh_votes_and_retries_on_the_noisy_prism_pair.py) compares the exact rational returned masses with a direct thermal sum on two arithmetic controls with $n=2$, $U=27$, 128 seeds and one layer. They exercise $W=0,1$ with base error $1/3,1/4$ respectively. The cache biases are about $`9.91\cdot10^{-24}`$ and $`1.05\cdot10^{-45}`$. Forced calls to the public floor routine take both wrong majorities through a failed ordinary scan or omission, and each tilted outcome through all 19 scaled transitions. These are reduced arithmetic tests.

The registered comparison uses the two polarity and viability combinations complementary to the [original replay](../experiments/check_an_empty_activated_sector_under_noisy_prism_decisions.py). For each packed input I recomputed the entire spin energy from occupied sites and the internal and endpoint edges. The old occupied shore is independent. I checked all link parities after the flip and both free first values of the physical tap.

| Activated group | Tap names | Sign | Gap | Reserve exponent | Debit comparisons over two visits |
| --- | --- | ---: | ---: | ---: | ---: |
| Empty | 41414323, 41414324 | 1 | 1 | 257350254 | 32115960 |
| Live | 41416333, 41416334 | 0 | 3 | 771205598 | 96347878 |

Each input has 16,057,964 logical spins and 50,709,314 name comparisons. The live groups have masses 181440, 259200, 276480 and 147456. I supplied the tested default lift, the computed energies, unmarked floor successes and the designated hot seed. On these tapes `NoisyPair.draw` first discarded that seed on the last successful thinning, retried and accepted it on the next visit after one failed debit comparison. Both returns were $(1,0)$. This exercises the actual retry control with supplied branches. It does not run hundreds of millions of independent decisions, print every microscopic clause or demonstrate a fast decision routine.

Run `python3 experiments/check_fresh_votes_and_retries_on_the_noisy_prism_pair.py --heat` at `8c0b198a` with NumPy and NetworkX. Omit `--heat` for the arithmetic and small voter calls only.
