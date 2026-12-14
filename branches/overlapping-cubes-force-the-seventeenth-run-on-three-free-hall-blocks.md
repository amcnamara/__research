# Overlapping cubes force the seventeenth run on three free Hall blocks

**The optimum is 17 runs, so naming a Hall clique needs five shared NOT gates.** This holds for three free ordered three-by-three blocks, even if the selector may return to any previously abandoned block. Four NOTs would allow only sixteen intervals of monotonicity. The lower bound uses a cube of eight inputs and an adjacent cube, plus the level comparisons for their faces. The argument is mathematical. The [Lean check](../lean/OverlappingHallCubes.lean) treats the overlap step and the [program](../experiments/check_seventeen_runs_on_three_free_hall_blocks.py) tests both the local premises and the actual output gates.

## The positive-permission problem

On two cliques of size nine set all cross permissions below the block diagonal present and all above absent. Use the 27 independent positive input bits for the three diagonal matrices. On each graph admitting a ten-clique, output eighteen membership bits of one. Negative behavior is unrestricted in the lower bound. Extract the block tag and a local four-set in a fixed order as in the [two-block calculation](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md#input-and-comparison). The first row block used coincides with the last column block used, and at least four vertices come from that block. Add earlier columns and later rows for the canonical lift. The extraction cannot introduce a change on a descending chain of positive graphs.

Use $L$ for the largest number of runs of identical reports on such a chain starting at the indicated input. A restriction cannot increase $L$. Any report change decreases $L$ strictly, even if the old report is still legal.

We use these [single-block facts and companion argument](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md#a-lower-bound-allowing-returns). The price $p$ of an empty menu is zero. Otherwise minimize over legal reports one plus the maximum price left after deleting one required cell. The sum of the prices is a floor on $L$. A full block has price five. A single hole has price four. The unique report surviving all its price-four restrictions, called its favorite, consists of the four vertices avoiding the endpoints of its hole. Different holes have different favorites. Two holes are aligned if in the same row or column. Their common restriction has price four when aligned and three otherwise.

For fixed other inputs of total price $K$, two aligned punctures cannot both attain $4+K$. Equality through their intersection and all same-price restrictions would force a common report outside their own block. Deleting a maximizing required permission in that other block keeps both at their floors, with the other price sum decreasing by one. This cannot continue to zero. Thus a full block costs at least $6+K$. At $5+K$ an outside choice admits the same descent. A local choice requires two aligned permissions, each deletion forcing the excluded pair at the floor.

## Three compulsory losses

Suppose the selector costs at most sixteen. Call its first reported block A. The required cells of a four-set form either three in a line or a two-by-two square. In the graph of alignment they form a triangle or four-cycle. Denote this cycle by $U$.

Delete any cell $u$ of $U$ in A while leaving the other two blocks full. The level is at most fifteen. It is at least fifteen by the full-block bound. Equality persists at every price-four restriction of A, including the intersection for any two neighboring holes. Thus the same word is reported for all $u$, and the distinct favorites exclude an A report. Call its block B and required cycle $V$.

At every pair of holes $(u,v)$ in $U$ and $V$ the level is at most fourteen. Block C is full, so it is at least $4+4+6=14$. The same comparisons connect the whole product through aligned steps and through every price-four restriction of either puncture. Both local tags A and B are excluded. Let $W$ be the required cycle of the common C answer.

Delete any cell of $W$ as well. **Every corner in $`U\times V\times W`$ has level twelve or thirteen.** Its price sum is twelve. Its three ancestors lost three successive reports. Emptying one large block entirely need not leave a selector of cost eleven. No [two-block optimal phase](three-changes-of-block-in-eleven-hall-runs.md) is assumed here.

## One cube and an adjacent cube

Take two consecutive holes in each cycle. The eight corners form a cube. For a cube edge, intersect its two inputs by imposing both holes in the varying block. This still has total price twelve. Call the edge high when the intersection has level thirteen.

Each square face contains a high edge of each direction. If two parallel edges were both low, their intersections would be two aligned punctures at the floor against exactly the same other inputs. A high edge forces its two corners to have identical reports. The perpendicular high edges of a face share a corner, so **at least three corners of every face have one common report**.

Suppose a face fixes coordinate A and its majority report belongs to A. On a high edge in the face, both endpoints carry this report. If the A report were lost at some price-four restriction of A, applying that restriction to both endpoints would create two aligned punctures at the floor. Hence the report must be the favorite of the fixed A puncture. This works for any fixed coordinate. In particular any given report is excluded from being a majority on at least one of the two faces normal to its own tag.

The following counting argument now uses only these two face properties.

* On any face a word occurs zero, one, three or four times. A word occurring at least three times on the cube must be a majority on some face normal to **each** coordinate, by splitting its occurrences across the two faces.
* Opposite faces have different majorities. A common majority would occur at least six times on the cube, hence at least twice and therefore at least three times on every face. This violates its exclusion on its own axis.
* Any majority word occurs on every face. Take a majority for that word normal to another axis. At most two of its occurrences can lie outside the requested face. Thus on any face we see both its own majority and the majority of the opposite face. Those two exhaust its four slots.

Choose one face majority $w$. On the axis of its own tag it is the favorite for one of the two fixed holes. Cross the opposite face by replacing the first hole with the other neighbor of the second on its cycle. Both new endpoints differ from the hole whose favorite was $w$. The shared face still displays $w$. In the new cube it must therefore be one of the two majorities normal to this axis. Neither can be $w$. This contradiction excludes sixteen runs.

The overlap uses one potentially different neighbor for each choice of $w$. The data on a single cube do allow consistent edge labels. The program examines its 4,096 possible sets of high edges. Of the 343 satisfying the parallel-edge test, just four permit a label on each connected component consistent with the favorites of perpendicular high edges. Each has two four-vertex components. There are 36 resulting tables of tags and favorite indices. All 1,296 paired tables fail the specified overlap even before checking deeper masks.

[OverlappingHallCubes.lean](../lean/OverlappingHallCubes.lean) uses arbitrary equality-testable reports. Theorem `crossed` proves the face majority from the two constant edges. Theorems `majority`, `twoNames`, `conflict` and `noExtension` verify the incidence argument and neighboring contradiction. The inputs to `noExtension` are the face and exclusion properties and availability of the specified neighbors. The price and graph arguments above supply them. With Lean 4.19.0 and `--trust=0 -DwarningAsError=true` the first theorem reports propext and the other four report propext and Quot.sound.

## Attainment and the real faces

Use the [eleven-run selector](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md) on A and B first, then the six-run selector on C. Once the pair is infeasible it stays infeasible on a descending chain. The total is at most seventeen. The sorted thresholds of these two levels, with zero merged into one and a separate positive gate clearing negative outputs, yield the [shared decoder](../experiments/check_the_seventeenth_hall_run_on_eleven_per_shore.py). Conversely, splitting each interval at a topologically next negation gives at most $2^q$ monotone intervals for $q$ NOTs. All positive words have the same weight, so each interval has a constant positive answer.

Run `python3 -Bu experiments/check_seventeen_runs_on_three_free_hall_blocks.py`. The emitted program has 58,013 entries before opposite output rails and 58,733 including them. There are five actual NOTs. Both polarities vanish on negative inputs. The interpreter checked all 36 output wires at 786,432 face entries, with overlaps counted on each face. A separate recurrence for the emitted answers gives the following results.

| Empty block | Largest number of runs on the face |
|---|---:|
| A | 12 |
| B | 12 |
| C | 11 |

Among the one-edge deletions in the original pair, 26,712 change block even though the old report survives. With C full, taking the first eighteen-bit mask from 4075 to 4074 changes B57 to A46. The actual ten-sets in hexadecimal are 7fc8 and bfe. Both are legal on the smaller input.

A 28-point chain through all three blocks visits seventeen positive runs with seventeen distinct NOT signatures. Its last change takes C from mask 47 to 15 after A and B become empty. The ten-sets 2fec0 and 3fe40 lift to 1,917,210 bits each on the twenty-vertex host with two isolates. Both pass their 4,920,896 clauses. The former lift loses precisely clause 4,920,352 after deleting cross cell $(7,17)$. The gate count is for naming the clique. The physical words are subsequent checks. The proof requires no sweep of the 27-bit lattice and yields no unrestricted matching lower bound.
