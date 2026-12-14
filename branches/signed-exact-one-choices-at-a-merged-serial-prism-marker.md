# Signed exact-one choices at a merged serial prism marker

[One additional parity](a-reused-parity-on-the-merged-serial-prism-guard.md) on the two-use names still admits a deterministic matching witness after eliminating the private affine coordinates. The original sampler retains every group weight.

**Result, family 947.** The projection to private starts works on every retained pattern of the [unpadded serial merge](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md). Its last signed formula can still be hard. On the following nonaffine subclass, the [numbered reader](../experiments/signed_exact_one_choices_at_the_merged_prism_marker.py) decides survival, recovers a priced group when one exists and samples the two original names exactly in expected polynomial time. Require each remaining scope to have three distinct names and three allowed words obtained by flipping one coordinate of a common center. Each name must occur on two scopes. The incidence signs may disagree. The merged guard supplies the constraints and the name map. No graph, signs, word or answer bit is supplied.

## What the projection always preserves

Use the [recovered patterns and canonical private settings](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#project-a-pattern-with-exact-weights) and [signed fork reduction](recovering-mixed-fork-starts-after-a-serial-prism-cycle-merge.md#decide-existence-from-the-received-clauses). Here is a structural reason that the width and sign tests **before the terminal grouped decision** succeed under the serial promise. This also explains exactly which choices are being forgotten.

In [Routes and SixGuard](../experiments/two_directed_choices_at_a_six_regular_mixed_prism_guard.py), the rail and lock values are fixed within a case. Every private pool site is either ordinary or prescribed. A pool head has a rail among its two targets, by the sorted deficit order. An inactive route head has only pool targets. After the prescribed values are imposed, these additional rows give at most unary restrictions on the core. A single-successor step on either real route has a fixed blocker as its second target. Pin the dominators, including the red and blue clause and fork boundaries in their respective colors. An incompatible pin ends the case.

* The two starts $x,y$ of a blue fork have the exclusion $`\neg x\lor\neg y`$. On either serial arm a high occurrence demands that its predecessor be high. The first predecessor is the corresponding start.
* With entries and exits high, a one- or two-place red request is a positive clause on its occurrences. A three-place request on $u,v,w$ has an internal split $d$ and merge $j$. Its tests are
```math
 (u\lor d),\quad(\neg d\lor v\lor w),\quad
 (\neg v\lor j),\quad(\neg w\lor j).
```
  If the merge is forced low, propagate the resulting lows at $v,w$. Otherwise take it high. A prescribed split either asks for $u$ or for $`v\lor w`$. A free split asks for $`u\lor v\lor w`$. The remaining requirements on occurrences are upward closed apart from the blue implications and the fixed low pins.

At fixed starts, the greatest permitted vector on any arm is a prefix of ones. A position is high exactly when its start is high and there is no forced low at that or any earlier position of this arm. Test the high pins and the positive requirements there. This is an exact existence test by monotonicity. [MergedForkPrefix.project](../lean/MergedForkPrefix.lean) proves this statement for arbitrary arms, rank functions, high and low pins and upward closed predicates. No assumption forces either start to be high.

The [implementation](../experiments/recovering_mixed_fork_starts_from_a_merged_prism_guard.py) realizes the projection by eliminating variables. After units and pure literals, each remaining occurrence has its only negative use in the implication to its predecessor. Resolution substitutes a preceding variable into positive requests and splices the blue chain. The only remaining red internal variables are splits. Each split has just one use of each polarity and creates a positive request of width at most three. This description persists in any elimination order. Repeated underlying SAT literals have separate occurrence sites. When their projections coincide, duplicate literals can only reduce width.

Thus the remaining clauses are positive requests with disjoint start exclusions, after simplification. For feasibility one can raise either member of a free doubly zero pair and orient the starts as complements. A pinned pair is handled by simplification first. Further one-use-per-sign elimination among oriented choices is optional and saves a reverse trace. Pure choices, promotions and the trace yield one witness. The original sampler separately accounts for all primary words.

## Match what remains

The old affine test stays first. Otherwise on every scope intersect the legal assignments given by all actual signs. Reuse [PortGraph at unit weights](signed-two-use-prism-ports-as-general-perfect-matchings.md#build-an-unweighted-simple-graph) from [the earlier matching solver](../experiments/signed_prism_ports_as_general_perfect_matchings.py). Enumerate eight candidate centers, demanding exact equality of the table with the three single flips. The center is unique by coordinatewise majority. A three-element table is nonaffine.

Make one vertex per table. For a bit $b$ with center entry $c$ at this end, a matching must use this incidence exactly when $`b\oplus c=1`$. Equal signs are joined by an odd-length path, opposite signs by an even-length path. The internal vertices have degree two. A matching therefore uses both ends or neither in the first case, exactly one in the second. Every permitted choice has a unique internal fill. The implementation uses lengths one or three for equal signs, including parallel requests, and four for disagreeing signs. It rejects a global parity impossibility before adding the wires. The two-use hypothesis is checked before this rejection.

Apply [Edmonds' maximum cardinality algorithm](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/paths-trees-and-flowers/08B492B72322C4130AE800C0610E0E21). Recover every projected bit from one endpoint, reverse the eliminations and extend the starts by the greatest remaining dual-Horn word. Failure to match proves absence on this pattern. Failure of a recognition hypothesis leaves the case undecided. A positive case suffices to proceed. A negative answer requires all cases decided. The number of patterns is bounded by 64, and each matching graph has size linear in the projected tables.

Only the group restored from that witness receives the advance. The [original sampler](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#pay-for-the-empty-masks-after-the-swap) charges its full conditional mass once, includes both-zero starts in its late scan, counts all surviving constants and keeps the independent default. It uses the same correction for positive gaps on the edited measurements. There is no perfect-matching counting assumption. In particular distinct orientations or different auxiliary completions on one orientation must not be counted as equally weighted primary words.

## Two signs with no bridge and the same total parity

On a simple cubic graph give each edge a Boolean choice. At each vertex choose a signed incidence at each of the three edges and require exactly one true literal. Encode the five forbidden corners by five clauses. Use the [switched compilation](recovering-mixed-fork-starts-after-a-serial-prism-cycle-merge.md#an-unbounded-obstruction-to-both-uniform-starts) with one fresh auxiliary per corner and one last-to-first image exchange requiring the negative switch start to be high. Before the exchange the upstream all-one assignment works. The new requirement disables the easy branch. Both signs of each original choice occur at least twice on each scope among the five exclusions. Thus no pure literal removes one of these choices, and resolving the fresh auxiliaries reconstructs all five exclusions at each vertex. The recovered center bits are precisely the literal signs in generator order. Reversing a pair's naming flips **both** center bits for the same edge and leaves the matching problem unchanged.

The pre-orientation signed system also defeats q-Horn weights. As in the [earlier parity obstruction](recovering-mixed-fork-starts-after-a-serial-prism-cycle-merge.md#an-unbounded-obstruction-to-both-uniform-starts), these weights would survive the projection. But the two opposite corners consisting of the center and its complement are both excluded. Their clauses have total literal weight three and total budget two.

For a finite pair begin at $`K_4`$, distinguishing vertices $v,u$ joined in some perfect matching. Replace $v$ by $`S=K_{2,3}`$. Attach its three size-three-side vertices to the three former neighbors, the first to $u$. The old remaining triangle is intact. All signs are positive except for one selected endpoint on each of six disagreeing edges.

* **No solution.** Give all six internal edges of $S$ disagreeing signs. The wires have even length. Removing the five original vertices of $S$ isolates six odd paths, as well as the odd component outside. Each of these seven components needs a matched incidence to the deleted set. There are only five.
* **Solution.** Move one disagreement from an internal edge to an old edge at $u$ outside $S$. The five remaining disagreers inside form a connected graph with one cycle. Direct the cycle consistently and the remaining edge toward the leaf. Each vertex of $S$ takes its incoming disagreement. The even path at $u$ uses only $u$. All other old vertices are covered by the initial matching with $uv$ removed.

Both wire graphs have 26 vertices, no bridges and even total order. On the negative side an outside triangle remains. On the positive side an internal four-cycle through the changed edge now has odd length. Both pass even the entire relaxation replacing each vertex's exact-one constraint by odd parity. On any connected graph of even order, toggling the unique tree edge at successive leaves solves the all-odd boundary equations. Moreover every edge lies on a cycle and can change sign within this relaxation.

For the growing version start with vertices $(i,j,b)$ for $i,j$ modulo $`s\ge3`$ and one bit $b$. From $(i,j,0)$ join $(i,j,1),(i+1,j,1),(i,j+1,1)$. Match by the first type. Expand $(s-1,s-1,1)$ into a triangle, with its three external neighbors attached separately. The initial matching lifts by one internal edge. Use $v=(0,0,0)$, $u=(0,0,1)$ for the same replacement and tests. Every old edge is on a horizontal or vertical alternating cycle. The two connected replacement pieces route any such cycle through distinct terminals. All internal edges themselves lie on cycles. Deleting $S$ still leaves the outside connected, since deleting $v$ in the original bridgeless cubic graph cannot disconnect it. The two signs retain the same witnesses and obstructions, and the nonbipartiteness checks still apply.

Contract the two replacements and the first matching to obtain the square torus as a minor. This also certifies unbounded width. For example, in a tree decomposition the connected crosses formed by one row and one column give pairwise intersecting subtrees, hence meet one common bag. A bag meeting every cross must meet every row or every column. Before projection, elimination cannot join separate connected components, and every pair used for orientation is joined by an exclusion. Thus the surviving connected component also exceeds the previous logarithmic **size** test. Neither unit propagation nor pure literals eliminate the retained scopes. On generator labels a uniform choice on the smaller starts cannot satisfy even one untouched all-positive table. In $`K_4`$ itself with no replacement, the controls instead use zero, one or two disagreements.

## Original prices and returned words

[Tests at 0254763a](../experiments/check_symmetric_and_opposite_fork_choices_after_the_prism_merge.py) use signed primary rows and the recovered pattern for the growing tests. They also use [full numbered observations in the canonical bundle frame](../experiments/numbered_comparison_runs_at_the_coupled_coloring_guard.py) for the unexpanded $`K_4`$ at zero or one disagreement. The latter are shuffled runs of thirty comparisons, all fourteen local checks and both output addresses. No formula, graph or successor map reaches the numbered reader. The run decoder checks every received link and permutation destination, then [OneSix](../experiments/one_coalesced_cycle_at_the_original_serial_prism_tap.py) checks and reverses the single six-cycle. The original three-cycle API still insists on three-cycles only.

| Signed test | Primary sites | Blue forks | Disagreements | Outcome |
|---|---:|---:|---:|---|
| Unexpanded $`K_4`$ | 3,419 | 27 | 0, 1, 2 | Credits of 392 bits, absent by parity, 393 bits |
| Replaced $`K_4`$ | 6,823 | 53 | 6 | Four perfect matchings and a 780-bit group, or deficiency two |
| Replaced torus with $s=3$ | 20,439 | 157 | 6 | A 2,335-bit group, or deficiency two |

Both earlier uniform starts and the exact affine test miss throughout. Credit lengths measure the group acquired in this replay. The independent projection check compared 2,184 cases of zero to six pins on permuted small signed primaries to direct Z3 with the active lock fixed. Of these 681 were feasible, each with a restored private word. The test includes repeated input literals and arbitrary pins on either pool.

Each numbered case has 1,138,527 service blocks and 1,229,609,234 measured comparisons. For ordinary polarity the transposed primary slot is 999,181 and the final addresses are 1,004,184,601 and 1,004,184,602. With the tap inverted these become 999,180 and addresses 1,004,182,591 and 1,004,182,592. The yes case pays for a restored nonconstant primary group. In the no case one primary constant survives, so a marked outcome is still possible. The checker restores that constant instead. Both versions rescore every comparison on the returned physical floor representative and read $(0,1)$. The negative floor has marked probability $1/2$, while the positive has unmarked probability at most $1/(2+M)$ with $M$ the actual credited mass. The exact positive-temperature draw uses the inherited rejection procedure. These checks keep the repeated native clause lists implicit.

For reproduction with Python, NetworkX, NumPy, Z3 and Lean 4.19, run the following commands. The four larger replays run serially. The Lean theorem at cb4b23b9 uses no axioms. It verifies the prefix criterion with the upward-closure premise. Identification of the arm and gate constraints is the separate argument above.

```sh
export PYTHONPATH=experiments
python3 experiments/check_symmetric_and_opposite_fork_choices_after_the_prism_merge.py
python3 experiments/check_symmetric_and_opposite_fork_choices_after_the_prism_merge.py --printed 0 0
python3 experiments/check_symmetric_and_opposite_fork_choices_after_the_prism_merge.py --printed 0 1
python3 experiments/check_symmetric_and_opposite_fork_choices_after_the_prism_merge.py --printed 1 0
python3 experiments/check_symmetric_and_opposite_fork_choices_after_the_prism_merge.py --printed 1 1
lean +leanprover/lean4:v4.19.0 --trust=0 lean/MergedForkPrefix.lean
```
