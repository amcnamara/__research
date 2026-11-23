# A hot chain hides one counting unit

Put $n$ binary spins between two fixed endpoints. Each disagreeing neighboring pair contributes one unit of energy, so there are $C=n+1$ local terms. Equal endpoints allow exactly one zero-energy configuration. Opposite endpoints allow none. This open, zero-field Ising chain provides a test of a partition-function readout in a system whose raw description has an exact elementary solution. [Energy and ground states](../PhysicalPnp/HotChain.lean) · [Ising’s original chain](https://doi.org/10.1007/BF02980577)

At defect weight $z$, the transfer matrix has diagonal entries 1 and off-diagonal entries $z$. Its symmetric and antisymmetric directions multiply by $1+z$ and $1-z$ at each bond. Lean derives the recurrences by summing over the first internal spin. The partition sums with equal or opposite endpoints therefore satisfy

$$
Z_{=}+Z_{\ne}=(1+z)^C,\qquad Z_{=}-Z_{\ne}=(1-z)^C.
$$

At infinite temperature $z=1$, every derivative through order $n$ is identical. In the expansion in $u=1-z$, the first differing coefficient occurs at degree $C$ and its difference is one. At $z=(q-1)/q$, for any positive integer $q$, clearing the denominator gives two consecutive integers. With $S=(2q-1)^C$, they are $(S+1)/2$ and $(S-1)/2$. Computing one integer power reads the exact answer directly from this chain’s description. [Identities, derivatives and exact integer readout](../PhysicalPnp/HotChain.lean)

## What a single flag reveals

Draw a uniform spin configuration and report one success bit with probability $z^E$ given its energy $E$. At rational $z=(q-1)/q$, an equivalent finite trial chooses a uniform integer ticket below $q^C$ and accepts its first $(q-1)^E q^{C-E}$ values. The success probability is $Z/2^n$. Changing the hidden boundary condition changes that probability by exactly

$$
\frac{1}{2^n q^{n+1}}.
$$

A test using only the ordered flags and making an error of at most one third on each boundary condition must take at least $2^n q^{n+1}/3$ independent proposals. The bound follows by coupling the flags from the two chains. The difference in a test’s acceptance probabilities can grow by at most the single-proposal gap per query. A randomized final decision may use the entire transcript. [Single-flag probability and shot bound](../PhysicalPnp/HotChain.lean) · [Coupling lemma](../PhysicalPnp/WarmMeasurement.lean)

The test can also choose a new fugacity after every flag. If all its choices lie between $1-1/q$ and 1, every branch still has a single-step gap at most $1/(2^n q^{n+1})$. Lean proves the same shot lower bound for the full adaptive tree. Taking $q=1$ even permits every fugacity from zero to one. The observation restriction matters here. A supplied endpoint bit answers the raw ground-state question immediately, and spin-resolved measurements provide additional information. The example quantifies the cost of inferring a counting unit from aggregate accept/reject flags. Its transfer matrix also exhibits the gain available to a symbolic evaluator. [Adaptive protocol and bound](../PhysicalPnp/HotChain.lean) · [High-temperature verifier residue](../PhysicalPnp/HotReadout.lean)
