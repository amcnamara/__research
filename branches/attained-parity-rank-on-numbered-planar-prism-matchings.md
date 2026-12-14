# Attained parity rank on numbered planar prism matchings

Family 947. The [planar reader](planar-matchings-with-parities-on-reused-prism-ports.md) at 4056eed0 and cd5f408f charges the number of independent binary edge marks modulo vertex degrees. That charge can fall from t−1 to one, or even zero, on connected three-edge-connected planar graphs with every edge in some perfect matching. Both the observations and the matching graphs in this comparison come from the signed prism construction. A deterministic polynomial test recovers the smaller charge before exact sector counting.

## What matching theory already supplies

For a graph with a perfect matching, delete every edge which occurs in none, testing by removal of both endpoints. Each surviving component is matching covered. Its degree-equation difference space over the binary field is the cycle space Z. The true difference space D is the span of differences of perfect matchings. Equivalently it is the alternating circuit space, since symmetric differences split into alternating cycles and switching any one of them gives another perfect matching. Whole-graph differences span the direct sum over components, since one component can be changed alone.

For a connected component with v vertices and e edges, [Lovász, Matching structure and the matching lattice](https://www.sciencedirect.com/science/article/pii/0095895687900219), in the binary form stated by [de Carvalho and Little, Theorems 1.1 and 2.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r9/pdf/#page=3), gives
```math
 \dim D=e-v+1-b-p,\qquad \dim Z=e-v+1.
```
Here b counts bricks of the tight-cut decomposition and p counts those with underlying simple graph the Petersen graph. The unit-edge component also gives dimension zero directly. On planar components p vanishes, since the contractions preserve planarity. In a matching covered graph each shore of a tight cut is connected. Indeed each odd component requires a crossing edge, so exactly one odd component occurs per shore, and any separate even component would have an ineligible crossing edge. In the bipartite case b also vanishes. Thus after pruning, degree elimination is exact on bipartite graphs for every linear edge label. On planar graphs with label map L the gap
```math
 \dim LZ-\dim LD
```
can range up to the total number of bricks. It is zero precisely when $`Z=D+(Z\cap\ker L)`$. The [parent's 600-service example](../experiments/check_long_reused_checks_on_planar_prism_matching_grids.py) still needs its one bit. Switching a bottom rail preserves a matching and reverses the parity, so that direction survives eligibility and every valid affine identity. The example below demonstrates the gap even at the projected observations obtainable using disjoint signed name pairs. These dimension facts are prior results. The reader does not need a brick decomposition.

## Exact projection before counting

Use the [opposite-parity basis test](the-rank-of-feasible-matching-alias-defects.md) and the signed plane Pfaffians of the parent. The [implementation](../experiments/feasible_parity_rank_for_planar_prism_matchings.py) first acquires each shore's unsigned graph with its actual taps, offsets and constant multiplicity. Keep the parent's degree quotient and its target b, including each tap inversion. If the graph fails planarity, first remove ineligible edges. Require the remaining support planar. Already planar inputs need no explicit deletion, since the next calculation sees only realized matchings. Let k be the width of the resulting labels before the new projection. Define
```math
 Y=\{\bigoplus_{e\in M} l_e:M\text{ a perfect matching}\}.
```
An ordinary maximum matching supplies $`y_0\in Y`$ or proves emptiness.

Process the k coordinates in order. At step j the stored directions span the true projected differences on all earlier coordinates, and each direction is a combination of true differences **on all coordinates**. A direction's leading bit is its pivot. To test j start with the unit functional on j and xor earlier pivot coordinates in reverse order until the functional vanishes on every stored direction. This works because each direction is zero before its own pivot. The resulting functional a uses only j and earlier pivots. For each edge mark only $`a\cdot l_e`$, and use the two-character Pfaffian count for target $`1\oplus a\cdot y_0`$.

* Zero certifies that the functional is constant on Y. Record that affine equation.
* Otherwise unrank one actual opposite matching by the one-bit signed prefix counts. Subtract the reference label, then eliminate older pivots in forward order from that difference. All earlier nonpivot entries vanish by the induction hypothesis, and j is one because a was opposite. Store this direction with pivot j.

Each step either certifies a new leading affine equation or installs a new pivot. At completion the r pivots project the affine hull injectively and the k−r equations describe it exactly. This takes k one-bit tests and at most r one-bit unrankings, with no search through $2^k$ possible marks. A target violating a certified equation is impossible. For a remaining target, keep the **original** pivot coordinates on each edge and on the target, then count by the ordinary $2^r$ signed Pfaffians. Membership in the hull alone never certifies existence. For instance, on the planar complete graph on four vertices mark two incident edges separately. The feasible labels are 00, 10 and 01. The label 11 is in the hull but has no matching.

Prefix counts use the original global projection throughout. A perfect matching of any residual graph after fixing disjoint edges of a prefix combines with those edges into an original perfect matching. Therefore matching the remaining projected target is equivalent to the full equations on **those** completions, even if intermediate projected labels would be ambiguous in isolation. The same extension property gives the parent orientation's common Pfaffian sign on the minor. This proves exact unranking with cost $`2^r\mathop{\mathrm{poly}}\nolimits(|I|)`$. Opposite offsets, unary factors, choices of free interior bits, disjoint measured pairs, both shore masses and the full positive-temperature correction follow the parent unchanged. A shore exceeding the rank budget is a recognition failure unless separately proved empty. At the registered temperature and surviving original floor, taking the maximum r over shores gives the same expected cost for an exact draw of both queried names.

## Where the degree price survives pruning

Let B be a simple cubic three-edge-connected planar bipartite graph with t black and t white vertices. Expand only the black vertices to triangles, attaching each old leg to its own triangle vertex. In the resulting T every perfect matching uses an odd number of legs at each triangle. All t white vertices have one matching edge, so each triangle consumes exactly one leg. Thus matchings correspond bijectively to matchings of B, with the opposite internal edge forced at each triangle. Every edge is eligible. Indeed B decomposes into three perfect matchings by Hall's condition and regularity, and each internal edge in T is opposite an eligible leg.

T remains planar and three-edge-connected. A cut of size at most two cannot split more than one triangle. If it splits one, both crossing edges are already spent in the triangle. Deleting its old vertex from B leaves B connected, since a cut vertex of a connected bridgeless cubic graph would require at least four incident edges. Hence the three legs force the three corners onto the same side, a contradiction. An unsplit cut would descend to B.

Choose a reference perfect matching of B. At triangle i write $`A_i`$ for the occupancy of its nominated leg and $`D_i`$ for that of the opposite internal edge. Put $`z_i=A_i\oplus D_i`$. All z vanish on perfect matchings. Mark
```math
 z_0\oplus z_1,\ z_1\oplus z_2,\ldots,\ z_{t-2}\oplus z_{t-1}.
```
The binary degree equations allow toggling each triangle cycle independently, toggling precisely its own z. Thus the marks have rank t−1 modulo degrees. Explicitly every target along this path is the adjacent differences of its prefix sums. Their feasible rank is zero. Including even the component's fixed total matching parity as one more equation saves at most one direction. The [two-edge region join](../experiments/joining_planar_prism_matching_regions_at_recovered_edge_cuts.py) at 9412e038 cannot split this graph.

The same phenomenon leaves a live coordinate. Replace the mark between triangles 1 and 2 by $`D_0\oplus A_1\oplus A_2`$, up to the known polarity from the other shore. The remaining t−2 adjacent differences are independent on the triangle cycles. The new mark can change on true matchings, guaranteeing degree rank t−1 and attained rank one. For example take an even circular ladder with its rungs as the reference. Among the three nominated rungs in the new mark choose an adjacent selected and unselected rung around the circle. Exchange those two rungs for the two rails across that square. This toggles precisely one of the three selected rungs.

The gap can also occur on graphs with arbitrarily large grid minors. Subdivide every face of a cube into a k by k square grid. Its planar dual is four-regular with edge connectivity four, since a minimum cut corresponds to a shortest primal cycle. Truncate each dual vertex to a four-cycle in cyclic order. The resulting B is cubic and bipartite because each face has even length. A cut of size at most two either descends or splits a single four-cycle, which is impossible by the preceding argument since deleting one dual vertex leaves the rest connected. Contracting the four-cycles still exposes a full face grid. Nominate alternating internal edges in each four-cycle, and choose the three marked edges on three different four-cycles. Exchanging the alternating matching on just one of these cycles changes the live bit. This proves a growing rank comparison, without a hardness claim for these particular graphs.

## Physical marks without an extra copy of a name

One recovered mixed-end interior per vertex of T suffices. Its three minimizing choices are indicated in local positions 3, 5 and 6 of the active five-site ornament, with 4 duplicating 3. Translate positions by five on the other orientation. In the dormant ornament positions 3 and 4 are both one, and 5 and 6 both zero. Consequently, nominating an arbitrary different incident edge at each vertex could contradict an equality on the dormant shore. Instead nominate the perfect matching of T induced by the reference of B. Compare the 3 positions along each nominated edge and pair the two remaining positions in any local order along the other edges. Repeat with the other orientation on the same old interiors. These comparisons are compatible on both shores.

Each nominated edge has a distinct unused position 4 at **both** ends. Use one end of each of the two edges of a triangle's z for its left path mark and the other end for the right one. Realize each mark with one cycle of disjoint physical pairs through the corresponding bundles on both shores. Each bundle supplies 30 names. Use two names for successive links of the cycle and the other 28 for internal pairs. The XOR of the targets, adjusted for all signs, is exactly the specified parity, and any permitted assignment of the bundle parities extends by solving around the cycle. Replacing the second path mark frees one duplicate on each of triangles 1 and 2. Combine their leg duplicates with the unused internal duplicate at triangle 0 for the three-term replacement. The three dormant ones contribute a known flip. An unused duplicate at the white end of the first nominated leg remains for the query. Its 14 internal measured pairs leave two free physical names whose XOR reads the designated position. The two-bit flip preserves each observation and both one-site marginals are fair.

After the edge equalities and constant signs, the only further linear equations are these marks. Every nonzero combination of ordinary path marks contains at least two whole pairs of nominated edge variables. In the live version, adding any combination of whole pairs to the triple still leaves at least one term in each of three different pairs. Thus the affine elimination of indicators fixes none and identifies no two distinct edge variables even up to complement. The recovered three-state tables and unweighted graph are exactly those described above, up to relabeling and bit offsets. The effective degree rank is unchanged by a new basis of the deferred equations. No extra copy of an observed name was used.

## Independent checks on the numbered inputs

The [checker](../experiments/check_feasible_parity_rank_for_planar_prism_matchings.py) at 04eb496b traverses original twelve-bit minimizing choices in the recovered order of the old graph. It checks each physical component equation when all affected blocks have been assigned. This path uses no service matching. It reads the probe on an actual affine lift, checks the two single-site flips, and counts both shores independently.

The host is the same six-sided source as the parent, with 844,740 and 1,111,500 clauses (SHA-256 prefixes e9da41d5 and db49aeda). Here B is the cube. In the weighted comparison a spare interior transmits the first nominated bit through duplicate positions 3 and 4 on one shore. It has two choices at zero and one at one. The other shore keeps a factor three from this spare. Without this relay, adding a separate equality on the two spare interiors gives a disconnected factor of weight $2^2+1=5$ on each shore. Both layouts recover the same numbers.

| Observation | Pairs | Weighted and other masses | Lifts per logical word | XOR-one probability at ground |
|---|---:|---:|---:|---:|
| Separate component, no relay | 1,874 | 45 and 45 | $`2^{4791}`$ | 60/90 |
| Relay, all constants | 1,844 | 45 and 81 | $`2^{4820}`$ | 90/126 |
| Add old digit, target zero | 1,859 | 45 and 0 | $`2^{4805}`$ | 9/45 |
| Change only that target | 1,859 | 0 and 81 | $`2^{4805}`$ | 81/81 |
| One live mark and old digit, target zero | 1,829 | 24 and 36 | $`2^{4835}`$ | 42/60 |
| Change only that target | 1,829 | 21 and 45 | $`2^{4835}`$ | 48/66 |

On the all-constant relay, changing one target without the old digit kills both sectors. The old digit above is an **additional measured bundle** in the first parity, alternating between the two shores. Its sign is part of the input. The untouched probe names are (465012, 472372) and (531760, 543091). The signed reader also checks that including an observed endpoint in a probe is rejected. Each exact single-pair cell has half the corresponding XOR numerator in units of the common lift count. The cold positive-gap correction is below $`2^{-1000}`$ for these accepted cases and is included by the full sampling procedure.

With one printed layer and the effective cold weight raised to 487, the two constant old-digit signs give the following complete word costs after restoring all numbered copies. P=389,310 gives strict cutoff 1,094,934.375.

| Layout | Names | Clauses per word | Target zero | Target one |
|---|---:|---:|---:|---:|
| Bare | 117,209,671 | 221,906,700 | 1,140,450 | 1,060,095 |
| Decorated | 152,247,571 | 291,982,500 | 1,112,256 | 1,061,121 |

These are individual samples. They certify the signed backtrace. Strict passage for an entire distribution remains a separate question.

The separate logical replay on the 24-vertex ladder B recovers 48 service vertices and 72 eligible edges on each side. The earlier degree and two-edge-cut budgets reject at their default limits. Rank 11 becomes zero with 324 matchings, or one with 170 and 154 matchings according to the live target. Across 99 small graphs, testing all 16 target labels per graph gave 1,229 targets outside the hull, 124 empty cells inside and 231 positive cells. Every one of the 250 matchings was unranked and compared by its actual edges. One puncture control adds two forcing leaves on opposite sides of a complete three by three host. Removing ineligible edges leaves the two forced edges and a square. The planar test can use that remaining support.

Run `python3 -B experiments/check_feasible_parity_rank_for_planar_prism_matchings.py`. The [Lean 4.19 file](../lean/AttainedPrismRank.lean) checks the unit leg budget, the local opposite-edge equality and a binary right inverse for all path marks at trust zero. The graph reduction, rank algorithm, original sign recovery and complexity analysis remain mathematical arguments with the listed tests.

This improves the rank threshold on the conditional two-name problem. It leaves unrestricted parity rank, nonplanar eligible support and the general P = BQP implication open.
