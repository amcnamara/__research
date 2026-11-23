# One spin can encode a verifier’s entire witness count

Give a thermal system one distinguished switch. With the switch off, arrange that exactly one configuration has zero energy. With it on, arrange one zero-energy configuration per accepting witness. Put the system at defect weight $z=(q-1)/q$, with integer energies bounded by C. Let u be the probability that this one spin is on. The measured quantity is the population of a single binary degree of freedom.

The odds $u/(1-u)$ equal the ratio of the two sectors’ partition sums. Clearing $q^C$ in both sectors gives some integers N and D. At modulus $m=q-1$, all terms with an energy penalty vanish. The surviving ground terms give

$$ D\equiv 1\pmod m,\qquad N\equiv \#\text{accepting witnesses}\pmod m. $$

An observer is handed the odds in lowest terms, $a/b$. Common-factor cancellation is harmless here. The reduced denominator b divides D, so b is coprime to m and has a modular inverse, even for composite m. Since $aD=bN$, computing $a b^{-1}$ modulo m reconstructs the witness count when the modulus exceeds its known upper bound. The decoder takes only the modulus and the one measured rational number. It requires no calibration of the number of excited states in either sector. [Modular decoder and ground-sector theorem](../PhysicalPnp/ReferenceReadout.lean)

For a direct implementation on a verifier CNF, the switch guards each clause. In the inactive state a lock forces every declared variable to zero. In the active state the locks release and the original clauses determine the models. The exact population stays between one third and two thirds at the calibrated high temperature because the two sectors contain equally many assignments. A uniform deterministic polynomial-time algorithm for deciding positivity of the decoded count on every original verifier word would prove P = NP. The Lean theorem also proves the converse. The new target is the low modular information in an exact occupation probability. [Uniform construction and decision equivalence](../PhysicalPnp/ReferenceReadout.lean) · [Exact high-temperature sampling](hot-sampling.md)

## One equality bond and a finite number of binary places

The same decoder works on a linear-size network where each constraint touches at most three spins, each spin participates in at most three constraints, and the observed spin touches **exactly one equality bond**. The off sector still has one ground configuration and the on sector has the verifier’s accepting count. Excitations of the added wires are incorporated in both sectors. Only the ground-sector counts and the common bound on energy enter the modular argument. [Bounded-degree compiler](reference-spin-geometry.md) · [One-bond decision equivalence](../PhysicalPnp/SparseReferenceReadout.lean)

Let N be the number of spins, C the number of unit checks and q = 2ᵇ. Before reducing the population fraction, its denominator is at most $K=2^{N+bC}$. Distinct fractions whose reduced denominators are at most K differ by at least $1/K^2$. A scalar measurement with absolute error **strictly below** $1/(2K^2)$ therefore identifies the true fraction uniquely among those candidates. This accuracy takes a polynomial number of binary places as a function of the original word for any fixed bounded verifier. The measurement may need exponentially many trials to resolve them. [Rational-spacing proof](../PhysicalPnp/ReferencePrecision.lean) · [Polynomial on the original input](../PhysicalPnp/SparseReferenceReadout.lean)

Once the reading is supplied as integer ticks, recovering the rational need not involve searching every denominator up to K. Euclidean continued fractions and two endpoint checks suffice. For a meter record with h fractional bits, the decoder examines at most 2h+3 candidates. This gives a concrete cost for the digital part of reading the spin. [Executable reconstruction and operand-size bounds](rational-reconstruction.md)

## How a threshold can give the wrong answer

Three one-variable examples have three two-literal clauses apiece. Write a doubled positive unit clause as P, a doubled negative unit clause as N, and a tautology as T. At q = 16 the kernel checks the following readings.

| Source clauses | Switch population | Reduced odds | Count recovered modulo 15 |
| --- | ---: | ---: | ---: |
| P, P, P | 241/497 | 241/256 | 1 |
| P, N, T | 30/61 | 30/31 | 0 |
| T, T, T | 32/63 | 32/31 | 2 |

The unsatisfiable example lies strictly between two satisfiable examples. All use the same temperature and the same numbers of variables, clauses and literal occurrences. The order of the three populations already prevents either orientation of a threshold test on those numbers. [Checked values](../PhysicalPnp/ReferenceReadout.lean)

A binary chain provides an exactly soluble measurement control for this decoder. The free or pinned far boundary changes the remote switch population by $1/[2(2q-1)^{n+1}]$. The switch remains well populated. Resolving its tiny change with independent observations costs on the order of $(2q-1)^{2(n+1)}$ trials. Bringing a probe close to the changed boundary removes the dependence on the total length. [Remote-spin calculation and matched sample bounds](reference-chain.md)

The complexity of inferring probabilities and computing exact equilibrium averages has a substantial literature. Cooper proved NP-hardness for probabilistic inference in belief networks. Sinclair and Srivastava proved exact hardness results for aggregate observables including ferromagnetic Ising magnetization. The construction here specifies a single normalized switch population, a finite-temperature modular decoder, and the cost of observing particular readout interfaces. [Cooper](https://www.sciencedirect.com/science/article/pii/000437029090060D) · [Sinclair and Srivastava](https://arxiv.org/abs/1211.2376)
