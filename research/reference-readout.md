# One spin can encode a verifier’s entire witness count

Give a thermal system one distinguished switch. With the switch off, arrange that exactly one configuration has zero energy. With it on, arrange one zero-energy configuration per accepting witness. Put the system at defect weight $z=(q-1)/q$, with integer energies bounded by C. Let u be the probability that this one spin is on. The measured quantity is the population of a single binary degree of freedom.

The odds $u/(1-u)$ equal the ratio of the two sectors’ partition sums. Clearing $q^C$ in both sectors gives some integers N and D. At modulus $m=q-1$, all terms with an energy penalty vanish. The surviving ground terms give

$$ D\equiv 1\pmod m,\qquad N\equiv \#\text{accepting witnesses}\pmod m. $$

An observer is handed the odds in lowest terms, $a/b$. Common-factor cancellation is harmless here. The reduced denominator b divides D, so b is coprime to m and has a modular inverse, even for composite m. Since $aD=bN$, computing $a b^{-1}$ modulo m reconstructs the witness count when the modulus exceeds its known upper bound. The decoder takes only the modulus and the one measured rational number. It requires no calibration of the number of excited states in either sector. [Modular decoder and ground-sector theorem](../PhysicalPnp/ReferenceReadout.lean)

For a direct implementation on a verifier CNF, the switch guards each clause. In the inactive state a lock forces every declared variable to zero. In the active state the locks release and the original clauses determine the models. The exact population stays between one third and two thirds at the calibrated high temperature because the two sectors contain equally many assignments. A uniform deterministic polynomial-time algorithm for deciding positivity of the decoded count on every original verifier word would prove P = NP. The Lean theorem also proves the converse. The new target is the low modular information in an exact occupation probability. [Uniform construction and decision equivalence](../PhysicalPnp/ReferenceReadout.lean) · [Exact high-temperature sampling](hot-sampling.md)

## How a threshold can give the wrong answer

Three one-variable examples have three two-literal clauses apiece. Write a doubled positive unit clause as P, a doubled negative unit clause as N, and a tautology as T. At q = 16 the kernel checks the following readings.

| Source clauses | Switch population | Reduced odds | Count recovered modulo 15 |
| --- | ---: | ---: | ---: |
| P, P, P | 241/497 | 241/256 | 1 |
| P, N, T | 30/61 | 30/31 | 0 |
| T, T, T | 32/63 | 32/31 | 2 |

The unsatisfiable example lies strictly between two satisfiable examples. All use the same temperature and the same numbers of variables, clauses and literal occurrences. The order of the three populations already prevents either orientation of a threshold test on those numbers. [Checked values](../PhysicalPnp/ReferenceReadout.lean)
