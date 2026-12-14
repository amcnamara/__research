# A named perfect matching or the all-zero word on every ordinary graph

On a bipartite adjacency matrix of side $`n\ge1`$, the total search specification requires a named perfect matching whenever one exists and the all-zero incidence word on every infeasible input. Its exact shared-NOT cost is

```math
\left\lceil\log_2((n-1)^2+1)\right\rceil
```

at uniform polynomial size. The circuit also produces the positive decision bit for existence. The optimality statement applies to named search; the single decision output has its own lower-bound question. [Feasible-input circuit](optimal-shared-inversions-for-matching-by-forest-parity.md) · [Decision bounds](shared-negation-lower-bounds-for-ordinary-bipartite-perfect-matching.md)

Let $`w_{ij}`$ be the actual positive incidence outputs of the signed forest-parity matcher. The independent all-input lemma at `5a4c1f54` proves that these outputs form a partial matching contained in the input on **every** graph. It covers empty parity domains in odd components. The two reduced rails are disjoint even there. Setting just the positive reduced edges to one gives a single ordinary completion on which all positive output claims hold simultaneously, and the ordinary augmenting matcher always returns pairwise disjoint present edges. The distinction between a surviving zero and an empty domain is material to this application. [Independent all-input lemma](exact-propagation-time-for-the-optimal-matching-circuit.md#an-infeasible-input-still-gives-legal-edges)

Append the positive gates

```math
A=\bigwedge_{i=1}^n\bigvee_{j=1}^n w_{ij},\qquad W_{ij}=A\land w_{ij}.
```

On a feasible input the original circuit covers all rows, so $A=1$ and its full named witness is retained. On any input where $A=1$, the partial matching has at least one edge for each of the $n$ rows. Its distinct column endpoints must exhaust the other shore. This proves feasibility from the original adjacency bits. On a NO input $A=0$ and every named output is zero. The extra binary gate count is at most $n(n-1)+(n-1)+n^2=2n^2-1$. The only physical inversions are those of the previous circuit. A total selector must still satisfy the face-deletion lower bound on its feasible inputs. No claim about the minimum gate count of the decision bit alone is needed. [All-input emitter](../experiments/total_matching_witness_from_positive_row_coverage.py) · [Named-witness lower bound](the-inversion-cost-of-returning-a-perfect-matching.md)

## Discriminating inputs and replay

With row-major bit positions starting at zero, side-three mask 27 consists of a square and two isolated vertices. All nine forest domains become empty. The four cyclic permissions remain positively certified and the negative permission rails are all zero. The observed row-cover flag and all final outputs are zero. Mask 79 instead has an even connected component and no perfect matching. The prior output is mask 10, a two-edge matching. The new returned word is exactly zero.

The checker separately evaluates an ordinary augmenting matcher on the single minimal completion of the computed rails and compares each positive output to that run. On all 65,536 side-four masks it retains the 37,823 perfect witnesses, clears all 27,713 NOs, and checks the original edge bits on each. The NOs consist of 25,089 with an odd component and 2,624 with only even components. All 2,624 in the latter class had a nonempty prior partial word. The side-12 circuit has 1,982,024 entries including constants and seven NOTs. It clears a prior 11-edge word on a deficient even-component graph, rejects 27 relabelled opposite-imbalance biclique pairs, and accepts their single-edge repairs. Two repaired outputs were completed to 69,552 named bits and checked on each of the 178,848 original clauses and the port permissions. [Literal array comparisons](../experiments/check_total_matching_witness_from_positive_row_coverage.py)

Lean 4.19 checks that a shared AND/OR/NOT circuit evaluated on partial rails is sound on one common completion, and that disjoint input rails admit the completion given by their positive entries. Both declarations use only `propext`. The matching-specific partial-output premise comes from the independent graph lemma cited above. [Formal composition on shared wires](../lean/TotalMatchingRailSoundness.lean)
