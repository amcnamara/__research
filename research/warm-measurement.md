# Measuring a warm partition sum one bit at a time

Draw one of $N$ configurations uniformly. If its energy is $e$, toss $e$ independent coins with success probability $z=a/b$, where $b=2a+1$. Report one if every coin succeeds. A configuration of energy zero always reports one. The conditional success probability is $z^e$, so a fresh trial has success probability $p=Z/N$, where $Z$ is the partition sum. The instrument needs uniform draws and a procedure for evaluating the sampled configuration’s energy. It can start from a uniform configuration even when preparing a thermal equilibrium state is difficult. [Finite-coin proof](../PhysicalPnp/WarmMeasurement.lean)

There are two exact finite implementations. One draws each coin from $b$ equally likely digits and accepts the first $a$. The other uses a single uniform ticket between zero and $b^C-1$ for an energy ceiling $C$. A configuration of energy $e$ wins on its first $a^e b^{C-e}$ tickets. Every configuration receives the same $b^C$ tickets. The Lean equivalence `hitEquiv` counts the successful pairs, `digit_probability` checks the staged coins, and `trial_probability` calculates the reported bias. Each protocol reports one bit per trial. [Checked construction](../PhysicalPnp/WarmMeasurement.lean)

## How accurate must a verifier reading be?

Take a verifier that always halts within its clock $d$ on every witness of length at most $s$. Use the repository’s full space of witnesses and local histories, let $T=2d+1$, set $C=(T+1)^2+1$, and choose $a=2^{s+1}$. If a rational estimate $r$ of $p$ has absolute error strictly below $1/(2Nb^C)$, then rounding $Nb^C r$ to the nearest integer and taking its remainder modulo $a$ returns the exact number of accepting witnesses. The statement covers every such verifier and every input. The numerator fits in polynomially many bits for polynomial witness bounds and clocks. Resolving its last bit from observations is a separate statistical resource. [Normalized decoder](../PhysicalPnp/WarmMeasurement.lean) · [Word length and residue proof](../PhysicalPnp/WarmReadout.lean)

## A shot lower bound with a hidden parity pin

Consider the $n$-site parity device with one neutral setting and two fault settings per site. The even pin admits an energy-zero configuration. The odd pin admits none. Both have $3^n$ configurations and an energy ceiling of $n+1$. Their success probabilities in the experiment above differ by

$$
\Delta = \frac{a+1}{3^n b^{n+1}}.
$$

Give an observer $n,a$ and $t$ independent reported bits. The same randomized decision rule must work for either hidden pin. Couple the two experiments by using the same uniform random threshold for each pair of Bernoulli reports. Each pair disagrees with probability $\Delta$. If all $t$ pairs agree, the two runs can use the same private randomness and reach the same decision. Their acceptance probabilities differ by at most $1-(1-\Delta)^t \le t\Delta$. Error at most one third in each case requires an acceptance gap of at least one third, so

$$
t \ge \frac{3^n b^{n+1}}{3(a+1)}.
$$

At the fixed warm setting $a=2$, $b=5$, this gives at least $5\cdot15^n/9$ trials. For example, a two-site wire already requires at least 125. The proof permits any joint processing of the ordered reports and randomized final decisions. The bound counts independent binary observations under the specified protocol. Reading the pin from the original description settles these two instances immediately. A lower bound for raw verifier inputs would have to cover algorithms that can exploit those descriptions. [Coupling and shot-bound proofs](../PhysicalPnp/WarmMeasurement.lean) · [Parity device](../PhysicalPnp/WarmParity.lean) · [Goldstein’s primary paper on coupling](https://doi.org/10.1007/BF00533259)
