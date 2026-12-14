# A common switch on three Hall blocks

**The exact run count is $`17+3m+t`$** on three unrestricted side-three blocks, $m$ unrestricted side-two blocks and $t$ independent singletons. The minimum number of shared NOTs is $`\lceil\log_2(17+3m+t)\rceil`$, with a polynomial-size upper bound. One singleton above the [side-nine case](overlapping-cubes-force-the-seventeenth-run-on-three-free-hall-blocks.md) costs one more run. The sixteenth singleton forces the sixth NOT. With five side-two blocks, the first singleton already forces it.

## The model and its local prices

Each shore is a clique on $n=9+2m+t$ vertices. All permissions below the block diagonal are present and all above absent. Each diagonal entry is a separate positive input bit. On every positive input the output names $n+1$ vertices of a clique by their membership bits. Negative outputs are unrestricted in the lower bound and zero in the construction. There is no restriction on returning to an earlier block or abandoning a still legal output.

Use the [ordered extraction](hall-witness-switches-on-ordered-triangular-block-hosts.md). The first row block used and last column block used coincide. From this block of side $h$ retain its tag and the first $h+1$ used vertices in a fixed order. The reverse extension uses all earlier columns and later rows. Extraction preserves equality, so a change of extracted answer costs a real change of output.

Write $L$ for the maximum number of constant runs of extracted answers on a positive deletion chain starting here. Under restriction $L$ cannot increase, and it decreases strictly when the answer changes. Write $p$ for the dynamic price, zero for an empty menu, otherwise the minimum over reports of one plus the maximum price retained by deleting one of its required cells. The sum of block prices is a floor for $L$.

Use the following [three-by-three facts](overlapping-cubes-force-the-seventeenth-run-on-three-free-hall-blocks.md#the-positive-permission-problem). The full block costs five in this dynamic game. Deleting one cell gives a puncture of price four. Its unique answer common to all price-four restrictions, its favorite, uses the four vertices avoiding both endpoints of the hole. Distinct holes have distinct favorites. Two punctures aligned in a row or column meet at price four. Against any fixed remaining blocks of total price $K$, these two punctures cannot both attain their floor $4+K$. Indeed equality on all price-preserving restrictions would give a common report through the meet. It must be external because the favorites differ. A maximizing deletion on that report forces both to remain at the floor with $K$ down one, impossible all the way to zero. This also gives $`L\ge6+K`$ with one full block. At the smaller floor an external answer admits the same descent, and a local answer uses an aligned pair of cells, each deletion forcing one of the incompatible equalities.

## The first three losses

Let $x$ denote the setting of the side-two and singleton blocks, called the companions. Write $p(x)$ for the sum of their prices. In this step any companion report may be lost by restricting $x$ to a setting of price one less, by the [companion rule](two-different-deletions-before-a-common-hall-restriction.md).

Suppose $`L\le16+p(x)`$ at three full blocks. If the answer is in the companions, lose it there and retain this bound with the smaller price. Otherwise call its block A. Choose two aligned cells required by this answer, and delete either one. Both resulting levels equal $15+p(x)$ by the full-block bound on B or C. The same equality through their meet and through all price-four restrictions of A forces a common answer outside A.

Whenever this common answer is in the companions, restrict them once and retain the simultaneous bound. The earlier A choice need not survive. The aligned pair in A is now fixed. When the common answer comes from B, choose two aligned cells it requires. The resulting four pairs of punctures all have level $14+p(x)$ by the full-block bound on C. Their meets keep this floor along each coordinate. Price-four restrictions force a common answer outside A and B. Descend again on any companion answer until it comes from C. Delete either of two aligned cells required in C.

Thus there is a single cube of eight triples of punctures at some setting $x$, all of level at most $13+p(x)$. The lower bound below needs only this cube. In particular it does not require an optimal policy on a face where some of the large blocks are empty.

## The six low edges

For each cube edge use the intersection of its two corners, imposing both holes in the varying coordinate. Its level is at least $B(x)=12+p(x)$. Call equality low and any larger value high. Every face contains a high edge of each direction. Two opposite low edges would give the two incompatible floor equalities for an aligned pair against fixed companions and fixed other large blocks.

**The six edges remaining after deleting two antipodal vertices cannot all be low.** Consecutive edges of this hexagon are perpendicular. Their two intersections meet with price four on each large block, so equality forces the same report around the entire cycle. For each coordinate, the cycle contains a perpendicular edge on each of its two faces. A report in that coordinate would therefore have to be two distinct favorites, since all same-price restrictions of a low edge keep its report. A companion report can be lost simultaneously at all six edges. This forces all six low again after the companion price drops by one. Repetition to zero excludes that possibility too. This argument needs no upper bound at the corners.

## Reading one companion answer

Use [the prior descent](two-different-deletions-before-a-common-hall-restriction.md) with offset twelve. At $x$ call a corner covered if

1. its level is at most $B(x)+1$, or
2. all three incident edges are low at some $`y\ge x`$ of price $p(y)=p(x)+1$.

Assume all corners covered. Give each corner its own report in the direct case, or its common incident report at the earlier setting $y$ in the second case. The latter exists by perpendicular intersections. Any high edge reads both its endpoint labels by equality at $B(x)+1$. For an earlier certificate the comparison goes from the edge at $y$ to the same edge at $x$.

All high edges read one label. To see this, color each corner by whether its label equals a chosen high-edge answer. Each face contains a constant edge of each direction. If there is also an edge constantly of the other color, the bichromatic edges contain a six-cycle of the excluded kind. Here is a direct count. Each face has at least three corners of one color. Each color has two adjacent vertices and therefore three on each of two incident faces, giving at least four in total. With four corners of each color, each pair of opposite faces splits one color three to one. Take the three majority faces of that color. Together they count nine incidences. The four largest possible contributions are three for the shared vertex and two for each of its three neighbors. Equality forces precisely this star, with the opposite color on the antipodal star. All six edges between the stars are low, a contradiction.

If a high edge perpendicular to coordinate A reads an A report, it must be the favorite for this A puncture. An earlier certificate at either endpoint already gives a low perpendicular edge there with this report. If both endpoints are direct, any price-preserving A restriction losing the report makes both endpoints attain their floors, impossible for the aligned pair in the varying coordinate. The same holds for B and C. Both faces normal to any coordinate have a high perpendicular edge. Their distinct favorites force the common answer into the companions.

For clarity, the companion rule supplies a restriction $`a\le x`$ losing the common report at price $p(x)-1$. For each earlier setting $y$ it also supplies a restriction $`b\le y`$ losing that report at price $p(y)-1$, with $`a\le b`$. The choices of $b$ may differ. The [product proof](../lean/DescendingHallCompanions.lean) grants this rule for every number of side-two and singleton factors.

* A corner touching no high edge gets its earlier certificate at $x$.
* A direct corner touching a high edge loses its report at $a$, preserving the direct bound.
* A corner touching a high edge and certified at $y$ loses all three incident reports at its own $b$. They stay low there, so $b$ certifies the corner at $a$.

This preserves coverage down to price zero where the compulsory companion answer is impossible. The initial cube was directly covered. Thus the lower bound holds at every companion setting and gives $17+3m+t$ at the full input.

## Checks and cost

[HallCubeSwitch.lean](../lean/HallCubeSwitch.lean) uses the cube as a complete bipartite graph on four vertices per shore minus the antipodal pairs. Theorem `cut` checks all Boolean colorings, `noRing` checks descent given adjacent equality and simultaneous loss, and `shared` derives label equality for two witnessed edges from the face and six-cycle laws. The requirement of actual edges matters. Two isolated antipodal vertices may share a minority label. The graph arguments above supply the formal hypotheses, including `GridLaws.forced` of the earlier descent. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` reports propext for `cut`, propext and Quot.sound for `noRing`, and propext, Classical.choice and Quot.sound for `shared`.

Run `python3 -Bu experiments/check_the_switch_on_three_free_hall_blocks.py` for the [checks and gate arrays](../experiments/check_the_switch_on_three_free_hall_blocks.py). Among 343 high sets covering opposite edge pairs, 339 are connected after ignoring isolates. The four others each leave the excluded low cycle. Two adjacent cubes at one enabled switch do admit two high names in a partial table. Use aligned holes 0, 1, 2 in A and 0, 1 in B and C. On the 45 boxes of single holes or consecutive pairs, give a box level 14 if all its vertices are in the first corner's closed star or all outside it, 13 otherwise. Use A's first favorite inside the star and the switch everywhere else. The two canonical eleven-sets `1bfe` and `ffe00` pass all 225 comparisons including 35 voluntary changes. The six low edges of the first cube cannot descend together when the switch is disabled.

Use the [eleven-run pair](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md), then the six-run third block, then the side-two and singleton tables in order, taking the first live answer. Every proper restriction of a positive side-two setting lowers its local price. All these tables have constant size. Sorting the thresholds of their ranks, merging rank zero into one, undoing the sort and clearing inactive outputs gives the polynomial [shared decoder](../experiments/check_the_seventeenth_hall_run_on_eleven_per_shore.py). Each added NOT at most doubles the number of intervals of monotonicity on a chain. Positive words have fixed weight, so each interval carries one constant word.

| $m$ | $t$ | Side | Inputs | Plain entries | With opposite rails | NOTs | Checked inputs | Runs attained |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 10 | 28 | 58,130 | 59,030 | 5 | 543 | 18 |
| 5 | 0 | 19 | 47 | 60,534 | 63,954 | 5 | 641 | 32 |
| 5 | 1 | 20 | 48 | 60,750 | 64,550 | 6 | 643 | 33 |
| 0 | 15 | 24 | 42 | 60,580 | 66,100 | 5 | 33,323 | 32 |
| 0 | 16 | 25 | 43 | 60,815 | 66,815 | 6 | 66,092 | 33 |

The two side-20 completions each pass all 22,286,376 original clauses, with 8,682,903 named bits. The prior completion loses only clause 22,284,144 after deleting cross pair $(17,38)$. At side 25 both 13,371,498-bit words pass 34,320,576 clauses each. Deleting $(23,48)$ invalidates the previous word only at clause 34,317,528. The inversion theorem concerns naming a Hall clique. The SAT checks verify the subsequent completion. Neither a lower bound on unrestricted matching algorithms nor an implication under $`P=\mathrm{BQP}`$ follows.
