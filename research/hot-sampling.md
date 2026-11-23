# Can a nearly uniform thermal ensemble still encode the answer?

Given a CNF with d variables and C clauses, let E(a) count the clauses violated by assignment a. Take the defect weight z = (q−1)/q with q = 2ᵇ. The integer obtained by clearing the denominator of the partition function is

$$
I=q^C Z(z)=\sum_a (q-1)^{E(a)}q^{C-E(a)}.
$$

Modulo q−1, every positive-energy contribution vanishes and every zero-energy contribution is one. For a bounded verifier, use its count-preserving formula and choose b = w + k + C + 2, where w is the witness length bound and k sets the desired closeness to uniform. There are fewer than q−1 accepting certificates, including shorter words. Thus I modulo q−1 returns their **exact count**. The formula and the temperature are specified by the original word and the verifier. For every fixed k, a deterministic polynomial-time procedure deciding whether this residue is positive for all such verifiers exists exactly when P = NP. [Integer identity and raw-input decision equivalence](../PhysicalPnp/HotReadout.lean) · [Count-preserving formula](parsimonious-cnf.md)

The temperature here depends on the formula size. The physical assumption in interpreting the integer is access to the absolute normalization on its fine arithmetic grid. A device that returns configurations from the normalized ensemble supplies a different kind of observation. The parameter b and the bit length of the grid denominator bC both grow polynomially for polynomial witness and clock bounds. The numerical size of that denominator is $2^{bC}$.

Approximate counting and random generation have close connections for self-reducible problems. Jerrum, Valiant and Vazirani give reductions specifying accuracy and uniformity. Jerrum and Sinclair give a randomized approximation algorithm for the ferromagnetic Ising partition function. Recovering this particular integer residue places a finer accuracy demand on a scalar measurement. [Jerrum, Valiant and Vazirani](https://ics.uci.edu/~vazirani/JVV.pdf) · [Jerrum and Sinclair](https://epubs.siam.org/doi/10.1137/0222066)
