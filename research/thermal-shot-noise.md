# How many flags resolve one counting unit?

With ten internal spins and defect weight $z=1/2$, the two boundary conditions of the hot chain accept 88,574 and 88,573 tickets out of 2,097,152. Even a test processing all flags jointly needs **at least 19,767,541,817 independent samples** to succeed with probability $2/3$ on each case. The earlier bound from the single-ticket gap required 699,051. The larger figure accounts for the fluctuation in the many successful tickets both cases share. [Chain calculation](../PhysicalPnp/HotChain.lean) · [Noise bound](../PhysicalPnp/ThermalShotNoise.lean)

For Bernoulli success probabilities $p>r$, write $\Delta=p-r$. The overlap of their single-flag square-root distributions is

$$
B=\sqrt{pr}+\sqrt{(1-p)(1-r)}.
$$

It becomes $B^t$ for $t$ independent flags. Any randomized decision on the full transcript can only increase this overlap. A test with both errors at most $1/3$ therefore has $B^{2t}\le 8/9$. The elementary identity

$$
(1-B^2)\left(\sqrt{p(1-r)}+\sqrt{r(1-p)}\right)^2=\Delta^2
$$

gives $p(1-r)\le 9t\Delta^2$. This controls both endpoint variances. Counting the observed successes and testing against the midpoint of the two expected counts already gives both errors at most $1/3$ when $t\Delta^2\ge12p(1-r)$. Lean proves sufficiency by propagating a quadratic bound on each error through the binomial recurrence. [Classical lower and upper bounds](../PhysicalPnp/ThermalShotNoise.lean) · [Fuchs and van de Graaf on classical and quantum distinguishability](https://arxiv.org/abs/quant-ph/9712042)

For the chain at $z=(q-1)/q$, let $D=2^nq^{n+1}$ be the total tickets, and let $A$ and $A-1$ be the two hit counts. Put $K=A(D-A+1)$. Necessity gives $t\ge K/9$, and $t\ge12K$ suffices. The midpoint test uses an integer comparison. For every fixed $q\ge2$, necessity also gives $(2q-1)^{n+1}(2q)^n\le36t$. At $q=2$ this is $12^n\le12t$, compared with the previous bound proportional to $4^n$. At the cold endpoint $q=1$, the opposite-boundary model never hits and $K=2^n$. The two bounds then give the same exponential rate. [Ticket bounds and regimes](../PhysicalPnp/ThermalShotNoise.lean)

The lower bound also holds if the source supplies independent, clean qubits with amplitudes $\sqrt{1-p}$ and $\sqrt p$, or the corresponding amplitudes for $r$. Their inner product on $t$ copies is exactly $B^t$. Lean allows an arbitrary common isometry with ancillas followed by a joint projective measurement. The classical experiment supplies one outcome per proposal. Coherent access to a reversible preparation operation and its inverse is a different resource. For a known raw chain the transfer-matrix formula computes the numerator directly. These sampling results concern fixed-temperature observations. [Collective measurement bound](../PhysicalPnp/ThermalShotNoise.lean) · [Operator access in amplitude amplification](https://arxiv.org/abs/quant-ph/0005055)
