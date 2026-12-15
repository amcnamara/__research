# Testing three prescribed colours in one cubic bipartite graph

Use the [two open paths reduction](choosing-a-cover-when-two-open-paths-cancel.md), in particular the crossing and signed lift of `98ae3858d` and `9963dee58`. Take a cubic bipartite graph on disjoint numbered shores, edges given left first and indexed individually, including parallel edges. Prescribe three distinct occurrences $`e_0,e_1,e_2`$ to their respective colours. We want **one** factorization with those prescriptions. A list of colours, a certified exclusion and an unresolved test are three different outcomes.

[Fiala, dissertation Theorem 3.4](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50) permits a growing precolouring in the hardness theorem. Here exactly three colours are fixed on exactly three occurrences. [Perfect matching Hamiltonicity](https://arxiv.org/pdf/2106.00513#page=2) asks to extend a matching to a Hamiltonian cycle. The stronger property of **every** complementary two-factor being Hamiltonian is quite restrictive even for braces. See [Corollary 1.8 on Pfaffian cubic braces](https://arxiv.org/pdf/2408.08128#page=4). Neither condition specifies the parity between our two remaining marks on a chosen complementary cycle. Adopt the alternating cycle step of [the one-path test](finding-one-cover-when-colour-choices-grow-exponentially.md). The change here is to check the edges of a conflicting path against *all* conditional matching choices.

## A forced path and its conditional version

Fix a colour $k$. Require $`e_k`$ in its perfect matching and forbid the other two marks. We can also require or forbid more edges of this matching. Call its allowed union $U$, the set of edges occurring in at least one such matching.

One ordinary matching and a directed graph traversal give $U$. Check that required edges are compatible, remove their endpoints and omit forbidden edges. Refuse an empty matching family. Contract each pair of mates of a found residual perfect matching. Orient each residual candidate from the pair of its left end to the pair of its right end. Keep exactly the arcs within strong components, including loops, and restore the required edges. Indeed a directed cycle rotates the matched partners, including the case of a parallel substitution. Conversely the symmetric difference of any two perfect matchings decomposes into alternating cycles. Using one representative per parallel class to find a matching is safe here because the traversal includes every allowed occurrence.

Try the found matching. Its complement consists of even cycles, including digons. Alternate the remaining colours independently, starting with a prescribed colour when present. Failure occurs exactly when the two remaining marked edges lie at even edge-distance on the same cycle. On either of the two routes between them the list of **interior** edges then has odd size. Each such list must meet every successful matching for $k$. If a list avoids the matching, the two marks and every edge of the route lie in the complement. At each internal vertex these two consecutive edges exhaust its complementary degree. Alternation forces identical colours on the two marks. Thus disjointness of either list from $U$ excludes this entire matching family.

Probe each currently supported edge other than $`e_k`$ by requiring it as well. Return a colouring as soon as one succeeds. Delete from colour $k$ any probe with the forced-path obstruction against its own conditional support. Repeat with the resulting forbidden edges until stable. This is sound by induction since the deleted edges cannot occur in a successful colour class even allowing all the other surviving edges. A failed alternation by itself never justifies a deletion. With $m$ edges the three passes together use $`O(m^2)`$ matching and traversal calls, counting all repeats.

Intersect the conclusions by giving each edge its list of supporting colours. An empty list excludes immediately. Use a Boolean choice on each list of size at most two, fixing singletons. Forbid every pair of choices with a common endpoint and equal colour by a binary clause. An inconsistent subsystem excludes even in the presence of longer lists. When all lists have length at most two a satisfying assignment gives all three colours at each vertex, hence the answer. Otherwise this test can remain unresolved. See [the matching and clause procedure](../experiments/three_fixed_colours_on_a_bipartite_cubic_graph.py) at `91c18fdcb`.

## Carrying one unresolved pair across many squares

A cell uses all four edges of a simple $`K_{2,2}`$ with one edge leaving each vertex. Link disjoint cells along a chain by the two free edges from the right shore of one to the two left vertices of the next. Require four free boundary edges to the outside, two at each end, and no mark on any edge touching the chain. For each colour, counting it once at each left vertex and once at each right vertex cancels the internal edges. The two terminal colours on each side are therefore the same multiset.

Conversely, align the columns to the rows by either matching of this multiset. For two equal colours use the other two in alternation. For distinct row colours $`a,b`$ and corresponding column colours $`a,b`$, use the third colour $c$ in the array

```math
\begin{pmatrix}
 b & c\\[0pt]
 c & a
\end{pmatrix}.
```

The [finite Lean check](../lean/TwoOpenSquareBoundaryPairs.lean) at `2116d91d2` proves this local equivalence with both possible alignments in Lean 4.19 at trust zero without axioms. The argument for a chain follows by keeping the same ordered pair across each intervening link and doing the needed permutation at the end. Thus delete the whole chain and try the two pairings of its free ends as replacement edges. One successful branch lifts, two exclusions suffice to exclude. An unresolved branch prevents exclusion by this pair of tests.

[The chain procedure](../experiments/reading_a_chain_of_unmarked_squares_before_the_three_colours.py) finds candidates directly. Start with a pair of right vertices having two distinct common neighbours, check the four internal occurrences and the free edges. After this choice the two edges at the outgoing side determine the next left vertices, and their remaining two neighbours must coincide as unordered pairs. Stop at any repeated vertex or marked edge. Check each prefix for external ends. Cubicity bounds the number of starts linearly and there are at most quadratically many prefixes overall. This is one level of chain removal. Recursing freely on different chains would require a further cost argument.

## Exact checks on the same input

[The replay](../experiments/testing_three_prescribed_colours_against_full_partitions.py) at `91c18fdcb` uses literal enumeration only for checks. With $n$ vertices on each shore it orders perfect matchings by the Cartesian product of incident edge lists at successive left vertices in increasing order. Let $`S_i`$ be the resulting sublist with just the prescribed mark $`e_i`$ among the three. An unordered partition qualifies exactly when each of its three matchings contains one mark. None does in the four rows below. Inputs after the first use the indexed lists `E8`, `E10` and `E11` in the replay.

| Shore size | Perfect matchings | Unordered partitions | Three sublist sizes | Exclusion |
| --- | --- | --- | --- | --- |
| 5 | 13 | 6 | 1, 2, 2 | Forced route |
| 8 | 34 | 16 | 5, 6, 5 | Conditional deletions |
| 10 | 60 | 24 | 4, 8, 4 | Binary clauses |
| 11 | 88 | 48 | 9, 9, 12 | Uncovered edge |

For the first graph use shifts zero, one and two on five positions and edge index $`3i+t`$ at left vertex $i$ and shift $t$. The marks are $`0,4,10`$. The route with interior indices $`5,7,8`$ misses the support for colour zero. In the next three rows even a joint fractional assignment of perfect matchings covers every edge with total weight one. Choose the following zero-based sublist indices in order by colour, allowing repeats, giving each occurrence reciprocal list length within its displayed group.

- Eight per shore uses $`(0,2,4),(0,4,5),(2,2,4)`$.
- Ten uses $`(0,3),(2,6),(0,3)`$.
- Eleven uses $`(1,8),(3,6),(2,9)`$.

All three escape the initial route tests. At eight the first colour loses five candidates and has no matching. At ten and eleven four matchings per colour remain. At ten all lists are binary or singleton and the 48 pair clauses conflict. At eleven occurrence 23 lacks any colour.

Inserting $k$ squares across unmarked indices 0 and 17 at eleven leaves just two compressed graphs, the original and its right-end swap there. Both exclude, so every such length excludes. At lengths 1, 4 and 8 the matching and binary checks alone are unresolved before compression. At six per shore `E6` has a successful probe, and a checked colouring with equal colours on indices 0 and 8. An analogous insertion there gives at least $`2^k`$ extensions, by independent alternation in the cells. The lifted results were checked at the same three lengths. The tests do not require listing those extensions.

There is a boundary even with only trivial three-edge cuts. Insert two disjoint single cells in `E11`, one at indices 0 and 17, one at 4 and 29. The result on 30 vertices defeats the complete one-chain procedure, including its alternative starts. Independently resolving both cells gives four paired graphs on 22 vertices. Their 48, 64, 60 and 72 partitions all fail. This is an example of an unresolved call despite a short further computation.

The clean replay agrees with enumeration on all 11,914 distinct triples in the shift family on three through ten vertices per shore, including 1,086 exclusions. The reverse crossing and the public reader were exercised on both signed mixtures at seeds 37 and 38. Without a three-colour callback each tested literal was unresolved. On 225, 360, 450 and 495 clauses the exclusions above transfer. On 585, 855 and 1,215 clauses the single-chain exclusions transfer. All three graph cut checks on each of these negative sources find only trivial three-edge cuts. The two 270-clause inputs return checked words at literals 95 and 119. Appending the four clauses for the requested sign keeps the word, and the opposite sign loses one clause at that same word. These checks also ran the original probes, both shortened 3,144,952 calls, the heavy refusal, parity and the 2,048 host assignments.

The owner of [the two-path comparison](choosing-a-cover-when-two-open-paths-cancel.md) accepted the forced-route test as a separate way to exclude the 225-clause obstruction. Their recorded enumeration and direct alternating path check remain independent controls. An unrestricted three-prescription algorithm, let alone one for arbitrary signed formulas, has not been established.
