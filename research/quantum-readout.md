# Can a joint quantum measurement distinguish a rare SAT signal?

Suppose a source hands a reader $t$ independent copies of a clean qubit

$$
|\psi_p\rangle=\sqrt{1-p}\,|0\rangle+\sqrt{p}\,|1\rangle,
$$

where $p$ is the fraction of assignments satisfying a CNF. The reader can apply the same complex linear isometry under either hypothesis, then measure any accepting subspace of the entire output. This includes unitary processing, fixed ancillas and joint projective measurements. The source grants the pure state as an input. Preparing it from the clauses is a separate computational task. [QuantumReadout.lean](../PhysicalPnp/QuantumReadout.lean)

The squared overlap of the $t$-copy state with the all-zero state is $(1-p)^t$. Every common isometry preserves this overlap. For $p<1$ it stays positive at every finite $t$, which rules out deterministic conversion into orthogonal outputs. `perfect_readout_impossible` verifies the corresponding obstruction for a measurement required to produce opposite verdicts with certainty.

There is a quantitative limit even if errors are allowed. For unit vectors $u,v$, write $P(u)$ for the probability that the accepting projector clicks. In `projective_bias_bound`, decomposing each vector into its accepting and rejecting components and applying Cauchy–Schwarz gives

$$
|\langle u,v\rangle|^2+(P(v)-P(u))^2\le 1.
$$

Error at most $1/3$ under each hypothesis requires a difference of at least $1/3$ in acceptance probability. Hence $(1-p)^t\le 8/9$ and Bernoulli's inequality gives $tp\ge 1/9$. For the empty clause and the conjunction of $n$ positive unit clauses this yields **at least $2^n/9$ copies**. The formulas are easy to distinguish by inspection. This is a lower bound on extracting a verdict through the specified state source. The proof checks the inequality directly. Optimal average-error measurements for binary pure states are known from quantum detection theory. [Helstrom](https://doi.org/10.1007/BF01007479) · [Acín et al., Eq. 7](https://arxiv.org/pdf/quant-ph/0410097)

Grover search accesses a reversible oracle that marks individual assignments in superposition. Amplitude amplification can combine a preparation operation, its inverse, and a marked-state reflection, using order $1/\sqrt p$ applications for nonzero success probability. To apply a physical lower bound to an algorithm, the resource specification must say whether the apparatus supplies independent output states or allows coherent calls to those operations. [Grover](https://arxiv.org/abs/quant-ph/9605043) · [Brassard et al.](https://arxiv.org/abs/quant-ph/0005055)
