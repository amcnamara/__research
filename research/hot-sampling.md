# Can a nearly uniform thermal ensemble still encode the answer?

Given a CNF with d variables and C clauses, let E(a) count the clauses violated by assignment a. Take the defect weight z = (q−1)/q with q = 2ᵇ. The integer obtained by clearing the denominator of the partition function is

$$
I=q^C Z(z)=\sum_a (q-1)^{E(a)}q^{C-E(a)}.
$$

Modulo q−1, every positive-energy contribution vanishes and every zero-energy contribution is one. For a bounded verifier, use its count-preserving formula and choose b = w + k + C + 2, where w is the witness length bound and k sets the desired closeness to uniform. There are fewer than q−1 accepting certificates, including shorter words. Thus I modulo q−1 returns their **exact count**. The formula and the temperature are specified by the original word and the verifier. For every fixed k, a deterministic polynomial-time procedure deciding whether this residue is positive for all such verifiers exists exactly when P = NP. [Integer identity and raw-input decision equivalence](../PhysicalPnp/HotReadout.lean) · [Count-preserving formula](parsimonious-cnf.md)

The temperature here depends on the formula size. The physical assumption in interpreting the integer is access to the absolute normalization on its fine arithmetic grid. A device that returns configurations from the normalized ensemble supplies a different kind of observation. The parameter b and the bit length of the grid denominator bC both grow polynomially for polynomial witness and clock bounds. The numerical size of that denominator is $2^{bC}$.

## An exact sampler with a counted fair-bit budget

Choose a uniform assignment and an independent integer ticket between 0 and $q^C-1$. An assignment with energy e passes on exactly $(q-1)^e q^{C-e}$ tickets. Its probability of passing is zᵉ. Conditional on acceptance, the assignment therefore has exactly the Gibbs distribution. The executable sampler returns the first accepted assignment and reports an empty result when its supplied draws run out. Lean verifies the law of this function by averaging over all independent finite inputs, including the empty tape.

With n as the input length and d as the formula arity, one proposal requires d + bC independent fair bits. The polynomial in `verifier_bits` accounts for all the declared variables and clauses of the count-preserving formula at that length. The chosen temperature yields 1 − Z/2ᵈ ≤ C/q ≤ 2⁻⁽ᵏ⁺¹⁾. Each proposal succeeds with probability at least one half, so the probability of exhausting r trials is at most 2⁻ʳ and the expected number attempted is at most two. The source contains the finite cutoff identities. Letting the cutoff grow gives almost-sure termination and that expected-cost bound for a repeat-until-accepted sampler. These results charge fair bits and proposal counts. The original tape machine's deterministic time for deciding the residue remains open. [Sampler, exact law, failure probability and polynomial bit budget](../PhysicalPnp/HotSampling.lean)

## Giving the observer every spin

Suppose every experiment returns an entire independent Gibbs configuration. For any randomized yes/no test g on a single configuration, the difference between its Gibbs and uniform acceptance probabilities is at most 1 − Z/2ᵈ. A uniform proposal already has the right output if it passes. Only the rejected fraction can change the answer. Lean proves the inequality for every bounded rational-valued g.

The observer can choose a new energy function and temperature after seeing each configuration, on the same finite configuration alphabet in the two hidden alternatives. Assume each setting in both alternatives has rejection probability at most $2^{-(k+1)}$. Comparing each alternative to the same uniform transcript bounds their decision-probability difference by $t2^{-k}$ after t samples. Error at most one third in both alternatives therefore requires $3t\ge 2^k$. This counts spin-only observations, even with unrestricted classical processing. Knowing which input formula specifies the hidden alternative gives a different decision problem. [Adaptive full-configuration bound](../PhysicalPnp/ThermalObservations.lean)

Approximate counting and random generation have close connections for self-reducible problems. Jerrum, Valiant and Vazirani give reductions specifying accuracy and uniformity. Jerrum and Sinclair give a randomized approximation algorithm for the ferromagnetic Ising partition function. Recovering this particular integer residue places a finer accuracy demand on a scalar measurement. [Jerrum, Valiant and Vazirani](https://ics.uci.edu/~vazirani/JVV.pdf) · [Jerrum and Sinclair](https://epubs.siam.org/doi/10.1137/0222066)
