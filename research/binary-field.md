# One deterministic field for every verifier formula

A single list of on-site weights can break every tie. Give bit i weight $2^i$ in integer units. The sum over its occupied sites is precisely the binary rank of the assignment. All $2^d$ ranks occur, from zero through $2^d-1$. For a formula on d declared variables, let E count its violated clauses and set $D=2^{d+1}$. The normalized energy is

$$H(a)=E(a)+\operatorname{rank}(a)/D.$$

The perturbation is smaller than one half. Every satisfying assignment lies below one half and every unsatisfying one has energy at least one. All energies are distinct because the rank can be recovered modulo D from the integer $D H(a)$. Every nonempty feasible subset has a unique minimum, with normalized gap at least $1/D$. The same linear field works across every formula of that arity. Thus on the ordinary verifier encoding, certification that a minimum is below one half decides acceptance. [Explicit field, gap and raw-verifier threshold](../PhysicalPnp/BinaryField.lean)

## What precision does the single setting consume?

For any fixed real-valued field of bandwidth W that isolates every nonempty subset with gap δ > 0, $2^d\le 1+\lfloor W/\delta\rfloor$. This includes fields with interactions. The binary field has bandwidth $(2^d-1)/D$ in its tie-breaking term and attains the bound at $\delta=1/D$. Its specification is short. Its smallest nonzero site coefficient is exponentially small. The formula’s yes/no energy bands are still separated by at least one half. [Range necessity](../PhysicalPnp/BinaryField.lean) · [Several settings with finite bandwidth](spectral-isolation.md) · [Random on-site alternatives](onsite-isolation.md)

The temperature needed to populate the exact lowest rank provides a control. In a tautology every assignment satisfies the formula, so ranks zero and one have a gap of exactly $1/D$ for d > 0. If the Gibbs probability of rank zero is at least two thirds, the first excited state alone forces $\beta\ge D\ln 2$ in these normalized units. The proof compares their two Boltzmann weights. The tautology has an immediate yes answer, at any temperature. This bound measures the cost of concentrating the ensemble on the chosen witness. [Two-level argument and tautology](../PhysicalPnp/BinaryField.lean)
