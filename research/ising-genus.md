# Growing genus in the routed verifier

Every field-free verifier graph compiled with time cutoff $t$ contains the complete bipartite graph $K_{3,2t+1}$ as a minor. Its orientable genus is therefore at least $\lceil t/2\rceil$. The physical spins still occupy a rectangle with a fixed maximum number of spins per site. Genus here describes the graph of pair interactions. The theorem covers every input, both certificate outcomes, and every number of auxiliary spins per bond. [Lean proof](../PhysicalPnp/IsingGenus.lean)

## The three connected sets

Choose any $m$ distinct nonempty clauses in a Boolean formula. The compiler supplies three disjoint sets of spins, each connected by the listed bonds.

| Set | Connections |
| --- | --- |
| Gauge spins | Adjacent gauges connect across the whole rectangle. |
| Variables | The first segment of the switch chain visits every variable lock. Each lock reaches a variable wire, and successive equality bonds connect all occurrence copies on that wire. |
| Guards | The remaining segment of the switch chain visits the guard of every clause. Its first switch lies past the last variable lock. |

Each selected clause has its own connected set, consisting of the partial OR values accumulated while reading the clause. Consecutive partial values share a gate bond. The seed joins this set to the gauges, any literal joins it to a variable wire, and the guard joins it to the guard switches. Different clauses have different accumulator spins. Contracting these connected sets gives $K_{3,m}$. Horizontal wires, vertical rails and private chains each expand to connected sets of physical spins in the proof. [Clause minor and contraction proofs](../PhysicalPnp/IsingGenus.lean)

The raw history encoder has radius $2t+1$. Its initial row contains $2t+1$ cells strictly to the left of the input, each pinned blank by its own unit clause. Lean follows the variable numbering through the encoder and proves that all these clause indices are distinct. This gives the stated minor directly on the raw verifier image. At the calibrated chain length, no two physical interactions share an unordered pair of endpoints. [Verifier minor](../PhysicalPnp/IsingGenus.lean) [Calibration and pair uniqueness](../PhysicalPnp/IsingNonplanar.lean)

## What genus implies for the calculation

Write $g$ for the minimum orientable genus. The minor $K_{3,m}$ has $m+3$ vertices and $3m$ edges. For $m\ge 2$, each face in a minimum-genus cellular embedding has at least four boundary edge incidences. If it has $f$ faces, then $4f\le 6m$. Euler's relation gives $m+3+f+2g=3m+2$, hence $m\le 4g+2$. Lean checks the arithmetic from those two explicit hypotheses. The surface facts and monotonicity of genus under graph minors are classical. Ringel's exact genus formula for $K_{3,m}$ is $\lceil(m-2)/4\rceil$ for $m\ge 2$. Setting $m=2t+1$ gives $\lceil t/2\rceil$ for $t\ge1$. At zero cutoff the separate five-vertex certificate still gives genus at least one. [Ringel, 1965](https://doi.org/10.1007/BF02993245) [Five-vertex certificate](ising-minor.md)

Cimasoni's surface Ising formula uses $2^{2g}$ spin structures. Its direct enumeration has at least $2^{2\lceil t/2\rceil}$ terms on this compiler's graphs. `padded_one_step` exhibits the same obstruction for a machine that accepts every input and certificate in one transition. Increasing the supplied cutoff grows the graph's genus while the decision still takes one transition. Any inference about the cost of another representation or of computing P versus NP requires a separate argument. [Cimasoni, 2010](https://arxiv.org/abs/1004.3158) [One-transition control](../PhysicalPnp/IsingGenus.lean)

The principal Lean entries in `PhysicalPnp.IsingGenus` are `clause_minor`, `blankClauses`, `verifier_minor`, `euler_bound`, `verifier_genus_arithmetic`, and `padded_one_step`.
