# Sharing original sites between three uniform-parity SAT cells

Three connected eleven-pivot cells can pass with probability above two thirds while each first group is uniform at its prescribed parity. Identifying fourteen sites in the same bank across all three cells still permits this at both parities. Identifying the fifteenth drops the best possible probabilities to 0.594474 and 0.622797. A deterministic word read from the same signed clauses still has loss zero. The distinction matters when a readout promises a uniform marginal for each emitted group. [Disjoint-cell construction](passage-probabilities-for-correlated-uniform-parity-sat-words.md) · [Exact conditional prices](../experiments/shared_first_sites_on_three_parallel_sat_cells.py)

| Shared first-bank and second-bank names | Best passage, even | Best passage, odd |
|---|---:|---:|
| 0 and 0 | 900365467/1073741824 $`\approx 0.838531`$ | 463156441/536870912 $`\approx 0.862696`$ |
| 14 and 0 | 180450381/268435456 $`\approx 0.672230`$ | 369918771/536870912 $`\approx 0.689027`$ |
| 15 and 0 | 638311299/1073741824 $`\approx 0.594474`$ | 83590335/134217728 $`\approx 0.622797`$ |
| 7 and 8 | 273725981/402653184 $`\approx 0.679806`$ | 92468291/134217728 $`\approx 0.688942`$ |
| 15 and 15 | 272008527/536870912 $`\approx 0.506655`$ | 35128317/67108864 $`\approx 0.523453`$ |

## Conditional marginals on the actual sites

The input has four sign patterns and four contacts per cell. Nine pinned pivots have zero loss. Each first roster $`X_i`$ has two banks of fifteen sites. Exactly $`h_j`$ names in bank $j$ occur in all three first rosters, with the same vulnerable sign. All remaining first sites are private to their own cell. Each partner roster $`Y_i`$ has thirty sites private to that cell. The prescribed normalized parity is the same $p$ for all three first groups. The three partner parities can be arbitrary. Keep the incoming pins and measured parities.

Write $`Z_i`$ for the smaller number of vulnerable first sites in the two banks of cell $i$. Every physical word incurs at least $`5\sum_i Z_i`$ failed original clauses. Each first exterior attains this bound by mapping its sites into its private partner through the signed coordinate bijection. The partner parity is enforced by the bank-wide sign adjustment in the four-pattern calculation. The maps agree at every shared name because they only read the common first bits. In particular, uniform first marginals give uniform partner marginals. The strict cutoff is $`45\cdot33/16=92.8125`$, so the attaining word passes exactly when $`\sum_i Z_i\le18`$. [Pointwise price and attaining map](uniform-parity-marginals-on-satisfiable-parallel-sat-stars.md) · [Lean verification of the bank price](../lean/ParallelBankSignCosts.lean)

Condition on the actual shared vulnerable bit pattern $s$, with $a,b$ set bits in the two banks. Its marginal at every cell is prescribed. The unnormalized number of private words of cost shell $z$ is
```math
 N_z(s)=\sum_{\substack{\min(a+i,b+j)=z\\a+b+i+j\equiv p\pmod2}}
              {15-h_0\choose i}{15-h_1\choose j}.
```
Thus $s$ has probability $`2^{-29}\sum_z N_z(s)`$. Conditional on $s$, all three prescribed single-cell distributions agree and their dependence can be chosen arbitrarily. Permuting the three cells preserves the objective. For each sorted triple $t$ of nonnegative shell indices with sum at most eighteen, write $`m_z(t)`$ for the number of coordinates equal to $z$. The unnormalized best passing mass is
```math
 V(N)=\max_{v_t\ge0}\left\{\sum_t v_t:\ \sum_t m_z(t)v_t\le3N_z\quad(0\le z\le15)\right\}.
```
The restriction of any coupling to its passing event gives such a packing. Conversely draw a packed triple with its indicated mass, assign its coordinates by a uniform permutation, and place every unused unit of the $z$ marginal at $(z,z,z)$. At an optimum every unused shell satisfies $`3z>18`$, since its diagonal could otherwise increase the objective. Within each chosen shell draw private subsets of the two banks uniformly conditional on their counts, weighting the counts by their two binomial multiplicities. Write the shared pattern once. This constructs a single named exterior and attains the exact unconditioned optimum
```math
 2^{-29}\sum_{a,b}{h_0\choose a}{h_1\choose b}V(N(a,b)).
```
For complete overlap the sum skips shared patterns of the wrong parity. Relaxing an identification only enlarges the feasible set because one may copy the common bit to the separated names. Monotonicity in each $`h_j`$ proves that fifteen is the first failing overlap along the one-bank sequence.

Each numerical instance supplies positive rational masses $`v_t`$ and sixteen nonnegative rational prices $`y_z`$. The verifier checks every good triple has $`\sum_z m_z(t)y_z\ge1`$, every capacity, and the exact equality $`\sum_t v_t=3\sum_z N_z y_z`$. Floating-point optimization can propose these certificates. Exact linear rational arithmetic supplies an alternate backend. Independent inputs with identical one-cell marginals are a different coupling constraint. [Verifier and alternate backend](../experiments/shared_first_sites_on_three_parallel_sat_cells.py)

## Signed numbered input and complete words

The receiver takes numbered clauses, the retained addresses and a complete incoming word. It obtains pins from the same greedy center and identifies each first roster by its four contacts with the pins. It verifies the four free sign patterns, the three private partner groups and the signed orientation of every shared site. For full overlap the twelve contact rows have the same first roster. Four are charged to each free packet and all twelve are checked. The receiver recognizes the three-way intersections even when their columns of incidences have size less than thirty. For every proper nonempty overlap, changing one common bit and one private bit in each first group preserves every measured parity and changes the shared parity. Conditioning on a separately fixed shared parity would change the experiment. [Signed receiver and complete-word sampler](../experiments/received_shared_sites_on_three_parallel_sat_cells.py)

The test uses both original printers at 18,810 and 24,750 clauses. It checks each physical word by evaluating the literal clauses, all ninety pins and every measured parity. It also constructs a zero-loss comparison directly from the received signs and an attainable word on each side of the strict threshold at both parities. The scope is the displayed connected signed construction. Incidence in a full compiled reduction is open. [Fixtures, input hashes and whole-word checks](../experiments/check_shared_first_sites_on_numbered_parallel_sat_cells.py)

## Which placements cross two thirds?

Let $`H=h_0+h_1`$ and $`a=\min(h_0,h_1)`$. The following are all the possible smaller-bank sizes for which the final word can pass with probability at least two thirds. Monotonicity extends the first row to every smaller total and the last row to every greater total.

| Total shared sites $H$ | Successful $a$ at even parity | Successful $a$ at odd parity |
|---:|---|---|
| 14 | All 0 through 7 | All 0 through 7 |
| 15 | 2 through 7 | 1 through 7 |
| 16 | 5, 7, 8 | 2 through 8 |
| 17 | None | 8 |
| 18 | None | None |

The first placement that fails is at fifteen shared sites for either parity. Every placement fails from seventeen sites at even parity and from eighteen sites at odd parity. At sixteen sites, moving one shared name toward a more balanced split can change the even verdict in either direction. The exact optima at $5+11$, $6+10$ and $7+9$ are $89702925/134217728$, $357735235/536870912$ and $89709451/134217728$. The middle one is about 0.666334. The two neighbors both exceed 0.66833. All three inputs have the same cardinalities of every whole first roster, private partner and common roster. [Complete placement census and three physical comparisons](../experiments/check_placement_of_shared_sites_at_the_parallel_sat_cutoff.py)

The two programs verified 76 decisions at 38 unordered placements in the transition region. Three nontrivial conditional optima were solved independently by exact linear rational arithmetic, and damaged certificates were rejected. On eight actual placements and both encodings, 480 output words were scored, including a positive-mass passing and failing word for each parity. The deterministic signed section scored zero throughout, compared with incoming scores of 153 and 141. The earlier whole-group reader returned zero at both endpoint layouts and rejected every proper nonempty overlap at its thirty-site incidence test. Changing two shared literal signs in just one cell preserves its prescribed vulnerable parity but violates the common-frame premise. Both altered encodings rejected this case. [Placement and sign checks](../experiments/check_placement_of_shared_sites_at_the_parallel_sat_cutoff.py)

Four Python suites passed from the clean signed c5c00e0e archive, covering the three-cell reader, placement census, pointwise price and disjoint-cell sampler. Lean 4.19.0 reproduced the bank partition and attainment lemmas. Generic sharp finite bounds for an integer sum at prescribed marginals admit a polynomial linear program by Corollary 2.2 of Padmanabhan, Ahipasaoglu, Ramachandra and Natarajan. Here the conditional capacities and the lift to a consistent named SAT word depend on the physical overlaps. This result contributes to family 947. [Finite-sum theorem](https://arxiv.org/pdf/2109.01591) · [Catalogue](../catalogue/results/941.md#result-947)
