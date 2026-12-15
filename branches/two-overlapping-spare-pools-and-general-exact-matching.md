# Two overlapping spare pools and general Exact Matching

December 15, 2026. Family 947. The [public reader of paired slots](../experiments/recovering_paired_slots_of_an_arbitrary_red_matching.py) and [decision interface](../experiments/testing_red_matching_after_pairing_signed_slots.py) are at `f3366516d` and `524ccae3a`.

**Result.** The two-pool problem below and Exact Matching on general simple graphs reduce to each other in deterministic polynomial time, allowing decision queries for search. The lower direction already uses two-by-two rectangles and three shared spare names. It survives a polynomial signed triple encoding. Neither the paired slots nor any graph, cut or correct starting branch is supplied to the reader.

Randomized polynomial construction follows from a known matching algorithm. Under the external premise $`\mathrm{P}=\mathrm{BQP}`$ the decision oracle would already have a deterministic polynomial simulation, since $`\mathrm{RP}\subseteq\mathrm{BQP}`$. This tool gives no implication for unrestricted satisfiability.

## What crosses the interface

Use the [one-pool problem](choosing-the-same-slots-for-two-sets-of-odd-demands.md) at `16cbc4948`. Before translation and mixing, slot $i$ offers a real rectangle and one of two spare pools.

```math
M_i=\{e_u+e_v:u\in L_i,\ v\in R_i\}\ \cup\ \{e_w:w\in C_{c(i)}\},\qquad c(i)\in\{0,1\}.
```

The left names, right names and spare names are mutually disjoint classes. Each rectangle has at least two names per side. Both pools occur and share at least three names. The observable data are finite vector sets and a target for the XOR of one choice per slot. Slot translations adjust the target by their sum. A common linear map need only be injective on the span of all differences once origins are chosen. Reject a residual target outside that span.

For signed input use the [local recovery conditions](choosing-a-witness-by-matching-hidden-odd-demands.md) of `d56cef8de`. They require the signed gate parser, independent local polar supports, generation by local rows and the retained affine links, and degree-three local reduction to a finite simplex or a restriction of one. The [multivariate quadratic comparison](recovering-choice-paths-after-every-parity-is-eliminated.md) remains applicable. Here the local presentation precedes elimination of the linking parities. A failure of those tests can return `outside`. The signed reduction below meets these tests on both answers.

### Recover the two budgets

A real point belongs to a vanishing XOR of four distinct entries within its own slot. A spare cannot belong. Find these points by equal pair sums. For each spare set test every translation matching some point to some point of the first spare set. Exactly one translation gives intersection size at least three. Existence uses the common names. After true alignment, a nonzero shift can align at most two names because the differences of distinct unordered pairs of the global spare simplex are distinct. Apply the translations and choose any globally shared spare as zero.

The nonzero spare differences are independent modulo the real columns. Adding the same spare unit to every real incidence vector preserves all their dependencies since each dependency has even cardinality by the sum on the left shore. Use the [labelled graphic realization and rectangle argument](choosing-the-same-slots-for-two-sets-of-odd-demands.md#public-recovery). Every resulting graph is bipartite and preserves each complete rectangle. Read the target in the direct sum of these incidence and spare spaces. A change of drawing transports the incidence target with the columns.

Build the old matching graph with two vertices per slot. An internal edge idles that slot. Each demanded incidence name has one extra vertex joining the sides where it is available. Sides from distinct slots can be paired if they have a common name, which they then both use. A perfect matching assigns one odd occurrence for each demand and pairs off all remaining occurrences. Conversely, start with any successful choices. Take one occurrence per odd name and pair the remainder. No pair can consist of both sides of a single slot. Remember actual edges on every lift, as in the [tight cut calculation](keeping-the-same-matching-edge-on-both-sides-of-every-tight-cut.md).

Colour the two types of idle edges separately. Give all other edges one further colour. For each possible pair of idle counts, test the spare target by processing the nonzero names in turn. Try all nonnegative multiplicities in each permitted pool whose sum has the prescribed parity. Store attained counts up to the two budgets. The zero spare fills all remaining places. This calculation is polynomial, and applies to arbitrary demands. Keep the realizing multiplicities. Any perfect matching with those two idle counts lifts by using them in the corresponding slots and then reversing the earlier translations. This proves the upper reduction even when a minimum total idle count would give no information about its distribution.

For clarity about the decision oracle, if the matching has $q$ edges, weight the two idle types by $1$ and $`q+1`$ and the remaining edges by zero. Prescribed counts give a prescribed integer uniquely. An edge of weight $w$ can be replaced by a private path of length $`2w+1`$. Colour $w$ of its odd-positioned edges red and all others blue. Matching both endpoints into the path contributes exactly $w$ red edges. Leaving them out contributes zero. The internal vertices rule out using just one endpoint. This also covers $`w=0`$. Only polynomially many vertices and quota calls are used.

Ask exact decision first. After a positive answer, try the edges at one remaining vertex. Remove both endpoints of the trial edge, subtract its red bit and query the induced remainder. A negative budget, excess budget, odd order or isolated vertex in a nonempty remainder is a dead branch. The empty graph accepts precisely budget zero. Some trial succeeds by extension, so committing only to a positive answer suffices. The [test adapter](../experiments/testing_red_matching_after_pairing_signed_slots.py) implements this for an interval of quotas on the recovered graph, keeping isolated vertices even after deleting all their edges.

### Prior price

I checked prescribed colour counts, matching with linear constraints, exact-weight matching, parity interpolation and conditional derandomization. For a graph already acquired, [Deza, Gerard, Ma and Pokutta, version 2, Theorem 3.4](https://arxiv.org/pdf/2607.11241v2#page=4) supplies one-sided feasibility and a construction with success at least $`2/3`$ in $`(q+1)^{h-1}\mathrm{poly}(|V|+|E|)`$ time for $h$ colours. Use $`h=3`$ and all acceptable count triples. One feasible triple suffices. Verify any returned word, and treat a failed random search as inconclusive. The case $`q=0`$ is direct. This prior removed the need to develop a new randomized algorithm. The same argument works for any fixed number of pools with the common alignment and a bounded-dimensional table of spare counts.

[Goel, version 1, Theorem A(a)](https://arxiv.org/pdf/2612.04427v1#page=4) gives deterministic time $`2^{2^{O((\log n)^{3/4})}}`$ on $n$ graph vertices for polynomial integer weights under the permanent lower bound invoked there. I retain that premise. [Du, version 4](https://arxiv.org/abs/2604.01571v4) is withdrawn. These results start from a graph. The [prior two-mark obstruction](what-remains-of-two-mark-matching-after-regular-star-recovery.md) concerns prescribed parities, while the present reductions preserve exact counts. No priority claim is being made for the matching algorithms.

## Why two pools already contain general Exact Matching

Take a simple graph with an even number $n$ of vertices, edges red or blue, and a desired red count $k$ in a perfect matching. Remove forced leaf edges with their two ends, adjusting the count. Handle isolated vertices, exhausted instances and impossible numbers of available edges directly. Add two disjoint four-cycles, one entirely red and one entirely blue, increasing the required red count by two. From now on $n$ and $k$ include this padding. It ensures both colours occur and both have unused edges. Every vertex has degree at least two. Let $`m_R,m_B`$ count the edges by colour.

For each edge $`e=uv`$ use **two** slots. Both have as right shore the same two private names $`p_e,q_e`$. The left sides are $`\{u,d\}`$ and $`\{v,d\}`$ with a common decoy $d$. Both slots use the pool of the edge colour. Supply three shared spares and two private spares for every edge of each colour, pooled by that colour. Require all true left names odd, the decoy and right names even, and the following many distinct private spare names odd. All other spare names have even target.

```math
a=2m_R-2k,\qquad c=2m_B-(n-2k).
```

These are nonnegative and available. The $`a+c`$ spare demands leave at most $n$ real slots. All $n$ are needed for the true left names. Thus every real slot uses a true name exactly once in total per vertex, there are no extra uses of any spare, and the private right names force both slots of an edge to be used together with the same right name, or neither. The selected edges form a perfect matching with exactly $k$ red edges. Conversely, use those two slots for each matching edge and fill the remaining slots with the prescribed spares of their own colour. This preserves witnesses.

### Finding the pairs from the input

After public spare alignment the real columns appearing twice are precisely the two decoy choices for each edge. Their pair identifies its two slots. In either slot take one such column and add it to each of the other two, nonrepeated choices. The results for endpoint $u$ are

```math
e_u+e_d,\qquad e_u+e_d+e_{p_e}+e_{q_e}.
```

Only the first recurs in another slot. Hence the public reader identifies the endpoints and their graph. The endpoint vectors, distinct repeated decoy columns and nonzero normalized spare vectors together are independent. This follows successively from the true endpoint coordinates, private right coordinates, and spare coordinates away from the origin. Check independence and reconstruct every local set before using the recovered coefficients. In these coordinates the target has all endpoint coefficients one, all decoy columns zero, and precisely the prescribed nonzero spare coefficients. Swapping the two colours swaps the name of the quota just as it swaps the matching colours.

More generally, suppose the same saturation test holds with $s$ nonzero shared spare requirements as well as $a$ red-only and $c$ blue-only, and with $r$ and $b$ slots of the two types. A matching with $t$ red edges uses $`2t`$ red slots. Assign private demands first. The shared ones can fill both sides precisely when

```math
r-a-s\le 2t\le r-a.
```

Indeed the number assigned to red is then $`r-a-2t`$ and the total fixes the rest. [Four Lean statements](../lean/TwoSparePools.lean) check the paired bits, saturation, this interval and the zero-shared-demand specialization. They leave graph and parser recovery to the argument above.

### A polynomial signed reduction

The [constructor](../experiments/recovering_paired_slots_of_an_arbitrary_red_matching.py) first uses one zero choice and a bit for every other choice of a slot. For each bit except the last, set its product with the sum of all later bits to zero. Two or more set bits violate the row for the penultimate set bit. Thus each local zero is the zero word or a unit. Append the XOR equations using the differences from the zero choices.

The path argument in the [earlier public reader](choosing-a-witness-by-matching-hidden-odd-demands.md) gives one independent polar piece per slot and affine multiplication tables on its vertices at degree three. All the local points survive here. After deleting any one slot, every normalized endpoint vector remains available from its other incidences, both right columns for that edge remain through its partner, and the other slots retain every spare direction. Therefore the remaining within-slot differences still span the entire syndrome space. The adjusted target belongs to this space, as do all its shifts by a single choice. No affine row can remove a local point. No nonlinear combination from other slots can add a local test either, since all the guard polars are independent. Thus public affine syndromes recover the promised menus up to a common injective change on the difference span and individual translations.

For the signed print, add the first guard to every other equation, retaining it as well. Its quadratic monomials are disjoint from those of every other guard. There are at least four of them. Select a row basis and call the [signed encoder](../experiments/testing_public_signed_triples_without_a_complete_border.py) with `preserve=True`. It has no short-row retry on this construction. Every bit appears in a retained quadratic monomial by preservation of the span. Each distinct monomial has one product name, allowing either sign of both inputs and affine corrections. Every parity chain then has at least four distinct inputs, since product names cannot cancel against the affine corrections.

The three fixed names have one seven-corner constraint. After fixing them each product has one ternary clause and its two binary implications with a unique common output. Every parity triple has four corners on its own support. In particular even the last triple contains a private auxiliary used on at most one other, different support. Thus the [gate parser](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) recognizes the types and recovers the row space by eliminating the private wires. It can extend a point by the same triangular gates. All choices of permutations and signs can be fixed deterministically. This proves the signed reduction without assuming that a random mixing heuristic finds a suitable print. The cost is polynomial in the supplied graph and again polynomial for the reader in the printed length.

The [disjoint comparison](../experiments/aligning_two_disjoint_spare_pools_by_incidence_paths.py) at `a047d2082` removes the three common names on this last graph family. Here each right name belongs to just one colour, so its own pool origin can be absorbed into that name. The companion test recovered both signs at 5,731 clauses. More general disjoint charts require separate hypotheses.

## Deterministic checks and their limits

The [range test](../experiments/recovering_a_prescribed_red_matching_from_two_idle_pools.py) in `f3366516d` uses maximum cardinality with minimum and maximum red count. It can lift either endpoint. To certify some gaps, put integer potentials on each spanning tree so every tree edge has its red bit equal to the sum at its ends. Starting at a root potential of zero, one may add half an integer to one tree class and subtract it on the other. If an edge has both ends on the same side, choose the shift to kill the error on one such edge. All edge errors remain integral. Every perfect matching uses the same total potential. Hence all red counts are congruent to the minimum modulo the greatest common divisor of the errors. Zero divisor means a constant count. Missing the whole requested interval certifies failure. Any remaining gap gives `outside`.

On a bipartite graph with one slot per edge, a smaller [construction](../experiments/encoding_two_idle_counts_on_a_hidden_bipartite_graph.py) at `7c5c4fc89` uses each true endpoint or a global decoy on its side. Align spares and subtract the common real corner. On a simple cycle the nonzero real labels appearing more than once are precisely the two types of endpoint vectors. Their sums occur once per edge. Checking these relations, independence and saturation recovers the matching problem, now with one active slot per selected edge. The two alternating matchings on a cycle of length $`2h`$ give red counts zero and $h$ when the colours alternate. All tree errors vanish and the last edge has absolute error $h$. The test is exact throughout this family. Each original affine direction remains available after deleting any slot. The open control identifies one red spare and one blue spare via a free final bit. This gives one more common spare with odd demand, so either of two adjacent quotas is permitted.

The [signed comparison](../experiments/checking_two_hidden_idle_pools_on_both_signed_trials.py) uses the older mixed printer on these finite cases. The last bit set to one requests zero red edges in the source. Zero requests one. A public interchange of colour names reverses the displayed count. The previous single-pool reader declines on all twelve prints. Both signs agree on every entry below. Loss reuses the accepted primary assignment on the other pin and recomputes its auxiliary gates.

| Primary bits | Open clauses | Clauses per pin | Open source word | Accepted source word | Rejected pin loss |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 33 | 39,664 | 40,588 | 4564453380 | 4564453380 | 14 |
| 55 | 184,806 | 184,898 | 19142501738745860 | 19142501738743816 | 9 |

The two original verifier probes use the 33-bit open clauses and 1,954,326,139 labels. The [shortened pair](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction) on 3,144,952 rows gives 270336 and either 306240 or 306242 under 393119. The heavy second call declines. The central parity control and 2,048-assignment fixed host passed. These checks concern those verifier interfaces. The new algorithm charges its own full clause parse, public recovery, graph calculations and output verification.

On the complete graph on four vertices minus one edge, colour two opposite edges red and the remaining three blue. The paired construction needs ten slots. Truncate the private pools to the largest required counts over the two trials. Both colours still have four private names. Both signs on 100 primary bits, 450 product gates and 8,745 clauses each recover all five graph edges. The one-pool and common real corner readers decline. The red range is zero to two, with modulus two. At source quota zero both methods return `4961582827144098511258140704`. At one both reject and the old primary values lose four clauses.

In 756 mixed four-vertex comparisons the adapter with a literal decision double agreed with enumeration on every call. The fast test returned 488 verified choices and 256 exclusions, leaving twelve feasible inputs open. Two independent alternating cycles of lengths four and six attain exactly $`\{0,2,3,5\}`$. The range and modulus one leave all four interior questions open. These tests implement neither a general polynomial deterministic decision algorithm nor the cited randomized construction.

The next missing public operation is recovery when the affine equations are already gone. On the paired family the two right occurrence parities equate two independent directions across each slot pair. Their local supports can therefore overlap in the quotient even before considering endpoint parities. The [sparse restoration guarantee](forced-triples-and-sparse-choice-paths-on-a-parity-quotient.md) assumes different incidence conditions. It gives no such reconstruction here. Once a usable display is recovered the decision-to-search argument above already applies.

For reproduction, run `experiments/testing_red_matching_after_pairing_signed_slots.py` and `experiments/checking_two_hidden_idle_pools_on_both_signed_trials.py` with Python 3.14 and NetworkX 3.6.1. The direct paired and corner tests need no graph recognition executable. The clean archive at `d98c1be0e` reproduced both logs byte for byte. Lean 4.19 with trust zero reported only `propext`, `Classical.choice` and `Quot.sound` for the arithmetic checks.
