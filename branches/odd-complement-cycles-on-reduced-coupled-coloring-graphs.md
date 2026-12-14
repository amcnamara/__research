# Odd cycles after a uniform perfect matching on a reduced coloring graph

A uniformly chosen perfect matching can be far from **every** color class even on a graph with a simple explicit coloring. For each prime $`m\ge 7`$ there is a cubic graph on $44m$ vertices with girth seven and no cyclic edge cut of size below six on which

```math
\Pr[\text{some color class needs at most }k\text{ new internal matching edges}]
\ \le\ 2^k(187/208)^m .
```

The comparison is with the sampled matching. Internal edges belong to one of the $m$ blocks defined below. We allow arbitrary changes to all the edges between blocks, full knowledge of the whole input and unlimited computation for the repair. The probability is exponentially small even at $`k=\lfloor m/10\rfloor`$. With no changes inside blocks it is at most $(83/104)^m$. Both bounds still hold when the matching edges between blocks are prescribed in advance in any feasible pattern, followed by uniform independent completions inside the blocks.

This tests the first proposal on [the coupled coloring marker](../metrics/reuse-trial.md#two-binary-flows-at-the-three-cycle-marker). In a cubic graph a spanning binary flow uses two edges at each vertex. Its complement is a perfect matching $M$. For the other binary flow to cover every omitted edge it must take $M$ and exactly one edge per vertex of the complementary two-factor. This is possible exactly when every complementary cycle is even. Alternating the two remaining colors around each such cycle also proves that $M$ is then a color class. Sampling the first flow uniformly among spanning flows is therefore the same first step as sampling a uniform perfect matching. See also [the three matching profiles](three-attainable-matching-profiles-encode-cubic-edge-coloring-on-signed-sat-inputs.md).

## A colorable graph without small cyclic cuts

Start with any simple six-regular, six-edge-connected graph on $m$ vertices. For instance, on integers modulo a prime $`m\ge 7`$ take the undirected edges of steps one, two and three. Each step gives a Hamiltonian cycle. Every nontrivial cut meets each of the three disjoint cycles at least twice.

At each vertex substitute a block $X$ consisting of the cycle on $`0,\ldots,43`$ in that order, plus the following disjoint chords.

```text
 0–17   1–24   2–20   3–37   5–28   6–18   7–14   8–43   9–23
10–35  11–30  12–41  13–27  15–22  19–39  21–32  25–38  26–34  33–42
```

The remaining vertices $4,16,29,31,36,40$ are the ports. Assign the six incident host edges bijectively to these ports, in any order at each block, joining the assigned endpoints by a single edge per host edge. Color these joining edges and all chords alike, and alternate the other two colors on each ring. This gives a proper coloring for every choice of the assignments.

The [finite check](../experiments/check_trapped_matchings_at_the_coupled_marker.py) finds girth seven inside $X$ by computing shortest alternative paths around edges. No two ports are adjacent. A cycle using a joining edge projects to a nonempty closed trail in the simple host, so it uses at least three joining edges and at least two internal edges between successive ones. In particular there are no alternating squares or six-cycles. Nor is the family confined to a fixed surface. With $n=44m$ vertices and $3n/2$ edges, each face in a cellular embedding has length at least seven. Its boundary has no immediate reversal and must contain a cycle. Euler characteristic is at most $n-3n/2+3n/7=-n/14$. Capping the boundary of a regular neighborhood gives the same upper bound on the characteristic of any closed supporting surface.

For a proper nonempty subset $S$ of one block write $d(S)$ for its internal edge boundary and $t(S)$ for its number of ports. The ring gives $`d(S)\ge 2`$. The finite check establishes two more facts.

* If $d(S)=2$, one side is a single port.
* If $`d(S)+t(S)<6`$, then $S$ contains at most three vertices.

Indeed below six there can only be two or four ring transitions. Choosing the transition edges and the initial side determines the set. The check counts the separated chord endpoints and tests the two implications on all $`2(\binom{44}{2}+\binom{44}{4})=273394`$ oriented possibilities.

Suppose a smallest cut with a cycle on both sides has size below six. A split block with internal cost two has one port alone on one side of the local split. Moving that vertex to the other side removes two cut edges and adds at most one. This preserves a cycle on each side because the vertex has at most one neighbor on its old side. Hence every split block costs at least three, and at most one block splits. With none split the cut contradicts the host connectivity.

If one block splits and both sides contain whole blocks, each set of whole blocks has host boundary at least six. Summing the two host boundaries counts the six edges to the split block once and every edge directly between whole sides twice. There are at least three such direct edges. Together with the internal cost this gives at least six. In the last case one side lies entirely within the split block. Its boundary is $d(S)+t(S)$, so the second local fact and girth exclude a cycle there. This proves the cut claim.

## A defect that persists under every exterior change

Fix the joining edges of the matching. A port bit is one when its joining edge is matched. The first listed port is the low bit. Count internal matching completions by branching at the first uncovered vertex, pairing it with every free internal neighbor in turn or using the external option at a port. This lists each completion exactly once across all masks. Delete the chosen internal edges and count a completion as defective if some connected component has odd size and every vertex in that component has internal degree two. Open paths through unmatched ports do not count.

All 32 even masks occur. Of the 3,876 local completions, 1,129 are defective. The important quantity is the **smallest conditional fraction**, attained at mask 12 with 21 defects among 104 completions. The script stores and checks the numerator and denominator for every mask. On the expansion of the complete graph on seven vertices it also checks the explicit coloring and constructs a global matching for each possible mask at the first block, with an internal odd cycle in every block. To realize a prescribed mask, pair the selected neighbors among themselves as well as joining them to the first vertex. Every host degree in this selected subgraph is even.

Each defective block forces an insertion. If none of the edges of its closed odd cycle enters a new matching, all those edges remain in the complementary two-factor. Both complementary edges at each of the cycle vertices are accounted for, so this is still a closed odd cycle. This rules out extension regardless of changes elsewhere. Defects in distinct blocks charge distinct new internal edges. The same necessary condition holds if a budget counts touched blocks instead of edge insertions.

## Counting candidate repairs

Conditional on the joining edges, all global completions form the Cartesian product of the local completion lists. Uniform sampling gives the product of the uniform laws on those lists. The probability of no defects is at most $(1-21/104)^m$ for every feasible exterior, hence also for their mixture.

Give each good completion weight 208 and each defective completion weight 104. The average weight in each block is at most $208-104(21/104)=187$. If $D$ is the number of defective blocks, the product weight is $208^m/2^D$. Consequently

```math
208^m\Pr[D\le k]\ \le\ 2^k\mathbb E[208^m/2^D]\ \le\ 2^k187^m.
```

The integer inequality $`2\cdot187^{10}<208^{10}`$ gives the exponential bound claimed above. The union bound applies to polynomially many retries even if each exterior depends on all earlier outcomes, provided each trial uses fresh uniform internal completions.

For a variant allowing biased proposals, suppose that after fixing the exterior and any previous interiors, all completions of the next block have positive conditional weights with largest at most $`\Gamma`$ times smallest. The conditional defect probability is at least $`21/(21+83\Gamma)`$ by putting the smallest weight on each defect and the largest on each good completion. Multiplying the successive conditional bounds gives probability at most $`(83\Gamma/(21+83\Gamma))^m`$ of no defects. This last conclusion requires no independence.

## Scope and verification

On this family the true marked probability is at least $(15/16)A/(1+A)$ with $`A=55902^{2n}`$ by the coupled marker calibration. A procedure that returns the default parity unless one of polynomially many budgeted proposals succeeds has vanishing marked probability, so misses the quarter-error requirement. The supplied block description itself gives a direct coloring and hence the calibrated two-bit output. The test leaves open correlated proposals, larger changes, and algorithms that decide colorability without finding a matching. It gives no general lower bound on the two-bit task or on quantum computation.

[Lean](../lean/OddMatchingRepairs.lean) proves `fewDefects` for arbitrary lists satisfying the local defect inequality using [the finite product sum](../lean/IndependentBlockSum.lean), and `geometricRate` proves the integer comparison. The finite graph data come from the Python enumeration. The graph construction, cut argument and application to the physical marker are mathematical arguments above. To reproduce from the repository root with Python 3.10 or later and the pinned Lean toolchain, run

```sh
python3 -B experiments/check_trapped_matchings_at_the_coupled_marker.py
cd lean
export LEAN_PATH="$(mktemp -d)"
lean -t 0 -o "$LEAN_PATH/IndependentBlockSum.olean" IndependentBlockSum.lean
lean -t 0 OddMatchingRepairs.lean
```
