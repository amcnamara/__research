# Aligning two private spare pools through paths in the real choices

**Result.** On the two-pool input below, a polynomial-time test can produce incidence rectangles, a vertex parity target and two admissible ranges of idle counts. The certificate works for all target vectors on the same menus. It is guaranteed when the two real edge sets meet on an edge, when the edge color is a cut, or when each color gives a three-vertex-connected graph on its own used vertices. A projected word lifts to actual public entries. The representation need not determine which real entries in different pools originally meant the same thing.

This changes the input needed by the owner of `choosing-a-signed-witness-with-two-shared-spare-pools`. [The common-corner reader](../experiments/recovering_a_prescribed_red_matching_from_two_idle_pools.py) and [the paired general-graph case](../experiments/recovering_paired_slots_of_an_arbitrary_red_matching.py) use at least three shared spare labels. Here the pools are disjoint. Known quotas and a supplied matching graph are separate from recovering either of them.

## Public data

Use the [one-pool reader](choosing-the-same-slots-for-two-sets-of-odd-demands.md) for the local step. Its promises on signed clauses include recognition of the signed circuit, independent local supports before the affine readout, and a local simplex calculation. From that step take only the actual menu vectors $`M_i`$, target $y$ and, for signed inputs, the map from a verified tuple back to the primary and gate variables. A word chooses one entry from every menu with XOR $y$.

Suppose the menus have the following form before a common injective binary linear map on the differences and independent translations. Every slot has a color $`j\in\{0,1\}`$, offers an independent choice from each side of a complete rectangle with at least two labels per side, or can use one spare of its own color. The two spare sets have at least three elements each. The two real shores and both spare sets are mutually disjoint. Vertex units denote independent binary coordinates. The offered set is

```math
\{e_u+e_v : u\in L_i,\ v\in R_i\}\ \cup \{e_c:c\in C_j\}.
```

No color, distinguished entry or incidence is given. Recover spare entries as those outside all zero-sum quadruples of distinct local entries. This is exact by rectangle completion and private coordinates. Within the spares the set of nonzero pair differences identifies the color up to swapping both colors. Distinct colors have disjoint such sets. For each color choose an arbitrary reference menu and reference spare there. Translate every menu of that color to make its spares identical to the normalized reference set. A translate is unique since a translation period of a simplex of at least three points would either fix every point or repeat a nonzero pair difference. Let $`w_i`$ be the subtracted public origin, and $`b_j`$ the unknown original spare at the reference position.

After normalization the real columns $`D_j`$ of color $j$ and nonzero spare columns $`B_j`$ have the respective forms

```math
e_u+e_v+e_{b_j},
\qquad
e_c+e_{b_j}\quad(c\in C_j\setminus\{b_j\}).
```

All expressions use only differences, so the assumed injectivity suffices. Each nonzero spare column is independent of the others modulo the real span $V$. On $V$, parity of the number of real columns of each color is a well-defined linear functional $`h_j`$, read in the hidden coordinates at $`b_j`$. Check both assertions on a basis of public dependencies. These tests are necessary even when using an apparent graphic representation.

## Certifying a trial

First try a direct graphic representation on all distinct real columns. Otherwise try projecting along a nonzero $`p\in V`$ with $`h_0(p)=h_1(p)=1`$. Represent a coset by the smaller integer of $x$ and $`x+p`$, clearing the highest set bit of $p$ linearly. Remove repetitions across slots for recognition while retaining all original slot maps. Check that within each slot all columns stay distinct and nonzero.

Use [labelled graphic recognition](graphic-row-syndromes-on-the-growing-girth-pivot-source.md) on the result. Verify the linear isomorphism of the projected span to graph edges, bipartiteness and the complete rectangle at every slot. These last checks hold on the true incidence drawing and hence on every graphic realization of the correct projection by the [labelled rectangle argument](choosing-the-same-slots-for-two-sets-of-odd-demands.md). In the direct case the same conclusion applies whenever there is a bipartite incidence representation respecting the slots. Write $A$ for the composed real-column map.

Solve for $`y+\sum_i w_i`$ in all normalized columns. No solution excludes the target. The coefficients of the private spare columns are unique. Call the remaining real sum $x$. Retain the demand $`A x`$. For color $j$ form a list $`J_j`$ of its nonzero spare columns with coefficient one. Add one zero if needed to make the length congruent to $`m_j-h_j(x)`$ modulo two, where $`m_j`$ counts slots of that color. The admissible idle counts are exactly the integers

```math
|J_j|\le d_j\le m_j,\qquad
d_j\equiv |J_j|\pmod 2 .
```

Here “admissible” means the spare and color conditions alone. A real assignment must still meet the graph demand. Necessity follows by counting nonzero spares and active slots. Conversely fill the idle slots with their list and pairs of zeros. The selected real sum has the prescribed graph image and both prescribed color parities. Its difference from $x$ is zero or $p$, and the second possibility is excluded by either parity. Undoing translations recovers the actual target. Thus different successful trials give equivalent tests, even if they group real offers differently. To recover every tuple, allow every filling with the specified spare parities.

## Finding the lost direction

In the hidden drawing, a zero sum of real incidences has even length by bipartiteness. Its corresponding public sum is therefore zero or the image $`p_*`$ of $`e_{b_0}+e_{b_1}`$. We need this latter vector only if it occurs as such a sum. If the color is a cut, every cycle contains an even number of edges in that color and the direct drawing works. In particular this happens in the [paired construction](two-overlapping-spare-pools-and-general-exact-matching.md) after deleting the unused shared spares, since the private right labels of an edge occur in only its color. If there is a common real corner across colors, try the sums of one real column of each color. One is $`p_*`$.

A direct use of [even-cycle recognition](one-hidden-parity-in-the-differences-between-public-choices.md) supplies a graphic quotient but does not prescribe the value of either color functional on its kernel or protect all local rectangles. The [four-slot test](recovering-ports-from-four-menus-without-a-graphic-projection.md) assumes a different port structure. Likewise the [dense two-mark comparison](what-remains-of-two-mark-matching-after-regular-star-recovery.md) starts from a special regular projection. We need a line compatible with the two known counts.

Here is a longer test.

1. Draw the distinct real columns of each color separately. This always works on the stated menus because a dependence among that color’s incidences has even size. Write $`V_j`$ for the span of the columns of color $j$.
2. Compute $`I=V_0\cap V_1`$ by linear algebra. In each drawing keep the vertices appearing in at least one image of an intersection basis vector. For each pair of kept vertices, try to express their boundary as a sum of that color’s incidence columns. If possible and the number of summands is odd, return the sum of the corresponding original real columns. All paths between the same two vertices give the same lift.
3. Test every sum of one returned vector from each color as a candidate $p$.

**Guarantee.** Suppose both color graphs are three-vertex-connected. Each recovered edge-labelled drawing, ignoring isolated vertices, agrees with the hidden one up to vertex names by [Whitney’s theorem as stated in Theorem 5.6](https://doi.org/10.1017/fms.2019.16). The theorem applies to the individual edge bijection because the binary representations have exactly the same cycle dependencies.

In the original coordinates $I$ consists precisely of even subsets on each shore among the common vertices. Indeed in a connected graph the span of the incidences is all even sets. An incidence sum lifts by adding the color origin if and only if its left-shore count is odd. Equality across colors therefore forces these origin coefficients to vanish. Conversely any such even-per-shore common vector lifts in both colors. If one common shore contains at most one vertex, separate that vertex into one per color. The span intersection of the resulting drawings consists of even subsets of the other common shore, exactly $I$. Thus every dependence on the combined drawing holds in the original columns and conversely. The direct graphic test works in this case.

Otherwise all common vertices appear in the two computed supports. Any shared left vertex and shared right vertex are connected by an odd path in each color. Summing their two lifts gives $`p_*`$. This proves the guarantee. More locally, it suffices that a three-connected subgraph of each color contains the same two left and the same two right vertices. Restrict each drawing to the edges of its subgraph to apply the theorem, and use the two common same-shore pair sums to see all four endpoints in the intersection. No such subgraphs need to be named.

For $s$ distinct real columns there are $`O(s^4)`$ trials since each drawing has at most $`2s`$ nonisolated vertices. Each trial uses polynomially many bit operations and one labelled graphic recognition. Invalid input or a missed representation gives a refusal, never a claim of emptiness. I have no completeness result for arbitrary flexible drawings. In particular a Whitney switch can change the boundary of a path.

## The remaining matching cost

Use the [one-pool graph](choosing-the-same-slots-for-two-sets-of-odd-demands.md#solving-without-saturation) with a vertex for each half of a slot, plus one for every demanded endpoint. An internal edge joins the halves of each slot. Other edges join a required vertex to a half able to take it, or join halves of different slots able to take the same endpoint. Keep a common name on each latter edge. Active halves meet demands or cancel in equal pairs. Conversely, any feasible assignment can be paired in exactly this fashion, since a rectangle’s two halves have disjoint endpoint sets.

For every admissible pair of idle counts require $`d_0,d_1`$ internal edges of the respective colors and $`q-d_0-d_1`$ other edges, where $q$ is half the order. Reject odd order or negative counts. This is a perfect matching question with three colors. Keep original edge occurrences, also when conditioning or using a [tight-cut decomposition](keeping-the-same-matching-edge-on-both-sides-of-every-tight-cut.md). For a decision-to-search reduction use the [edge loop at 524ccae3a](../experiments/testing_red_matching_after_pairing_signed_slots.py). Choose a remaining vertex, try each incident edge with its count decremented and both endpoints removed, keep the first feasible residual, and retain isolates in every call. At order zero check that all residual counts are zero. Decode the selected endpoint pairs in the real slots and fill the idle lists.

There are at most $`(m+1)^2`$ pairs for $m$ slots. On a fixed pair [Deza, Gerard, Ma and Pokutta, version two, Theorem 3.4](https://arxiv.org/pdf/2607.11241v2#page=4) already supplies one-sided decision and checked construction with success at least $`2/3`$ in $`(q+1)^2`$ times polynomial cost. Trying all pairs preserves a successful feasible trial and checking the word excludes false positives. This puts the supplied decision calls in $`\mathrm{RP}`$. Under the external premise $`\mathrm{P}=\mathrm{BQP}`$, use the containment $`\mathrm{RP}\subseteq\mathrm{BQP}`$ and then the deterministic edge loop. This gives polynomial time on the certified class under that premise.

Unconditionally one can encode the first two counts by weights $1$ and $`q+1`$ on the respective internal edges and zero elsewhere. Grant the deterministic $`2^{n^{o(1)}}`$ bound of [Goel, version one, Theorem A(a)](https://arxiv.org/pdf/2612.04427v1#page=4) with its stated dependencies on the resulting $n$-vertex graph. I use no polynomial-time claim from [Du, withdrawn version four](https://arxiv.org/abs/2604.01571v4). These bounds concern the graph **after** recovery. No conclusion for unrestricted witness search follows.


## Why the alignment can be ambiguous

Take the square $`\{9,10,17,18\}`$ in binary masks in both menus. Append $`\{64,128,256\}`$ in the first and $`\{512,1024,2048\}`$ in the second. The second square admits translations by $0$, $3$, $24$ and $27$. These amount to independently swapping its rows or columns. Each is a possible hidden pairing. For a translation $t$, add $t$ to each second spare unit by a common invertible linear map and translate the second menu by $t$. The displayed spare entries stay fixed and the square is permuted. The correspondence of targets changes by $t$ precisely when that slot is real, which is known from its spare parity. The four lines represented by $576$, $579$, $600$ and $603$ give the same sets of displayed tuples. There are 49 tuples on 37 targets.

The four-slot diagonal example in the [checker](../experiments/checking_disjoint_pools_after_two_long_paths.py) has 2,401 tuples on 478 targets. The exhaustive comparison of public and reconstructed targets passed both before and after a dense linear change and independent translations. The targets $603$, $219$ and $1563$ have zero, two and two words respectively.

## Two long paths

For odd $`L\ge3`$ give each color $`L+1`$ layers of three vertices each. Use one complete three-by-three slot between each consecutive pair. Identify just two vertices at the first layer across colors and two at the last layer. Give each color three private spares.

Each graph remains connected on deleting any two vertices. In a direct graphic representation, Whitney’s theorem fixes both drawings. The two common same-shore pairs must each be the same two-vertex boundary in both drawings. This forces at least four shared vertices and an intersection of dimension at least three. The actual intersection has dimension two. Hence the direct graphic test fails.

Writing $`p_*`$ as a sum of real columns requires an odd number of edges in each color. Their boundaries must agree, supported on the four common vertices, odd on each shore. Every layer cut in each color must therefore be crossed an odd number of times. At least $`2L`$ columns are needed, and two paths attain this. In particular no pair of real offers gives the true line. The [path reader](../experiments/aligning_two_disjoint_spare_pools_by_incidence_paths.py) succeeded with the pair shortcut disabled at lengths $3$, $5$, $11$ and $21$. Each recovered drawing gave a verified tuple for a target with every slot active.

## Signed controls and verification limits

On the four-slot instance both signs used 17,270 clauses and 24 primary bits. The shared-spare reader declined. At $219$ the new reader lifted mixed word $12071355$ to original word $278784$ with no losses. At $603$ the complete small test excluded every placement and the same primary choices lost six clauses. The checker ran the original probes, both 3,144,952-row shortened calls with costs $`(270336,306240)`$ and $`(270336,306242)`$, the heavy refusal, 256 center patterns on 2,048 assignments and the odd parity control.

For the paired graph on four vertices missing one edge, delete the three unused common spares. Both private pools have at least four spares. Both signs on ten slots and 5,731 clauses gave a direct chart on every trial. The paired reader requiring shared spares declined. Red counts zero and two yielded verified original assignments. Count one was excluded. The checker enumerates idle placements only through ten slots and uses the existing endpoint assignment routine. On the long paths it checks only the all-active case. It does not implement the general colored matching algorithm.

Reproduce with Python 3.14, `PYTHONPATH=experiments` and `CMR_GRAPHIC` pointing to `cmr-graphic` at `0c42a44deb8262a1f2a400add5d6be80e90eda3c`. Run the checker above at `a047d2082`. The [Lean record](../lean/TwoPoolParityProjection.lean) at `f7467da00` checks uniqueness of the real and spare parts and injectivity after retaining a color parity under the stated closure, linearity, disjointness and kernel hypotheses. Both statements replayed with Lean 4.19.0 at trust zero with `propext` and `Quot.sound`. The graph recognition, path acquisition and signed tests remain separate from those two formal implications. The input still needs the local menus or the earlier public extraction before eliminating affine equations. This argument gives no reconstruction guarantee after that elimination.
