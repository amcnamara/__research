# A nineteenth Hall run on two free blocks and a switch

Two ordered four-by-four permission blocks and one independent one-by-one block require exactly **19 constant runs** on positive descending chains, even if any legal report may follow any earlier report. The [two free blocks alone](eighteen-hall-runs-when-either-block-can-be-revisited.md) require 18. The minimum stays at five shared NOTs.

Each shore of nine is a clique. Cross permissions below the block diagonal are present, above it absent. All 33 other bits are independent. On a graph admitting a ten-clique the output must name ten vertices of one. Negative outputs can be arbitrary. Extract a block tag with a five-set in either large block or both vertices in the last block. Indeed the first block supplying a row equals the last supplying a column, since a smaller index uses a forbidden cell and a larger one leaves at most nine names. At least one more than the local side size is selected in that block. Take the first required number in public order. This can only reduce the number of runs, and adding all earlier columns and later rows canonically restores a valid report.

## A voluntary change that costs the extra step

Take the [returning selector on two smaller blocks](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md#when-the-selector-may-never-return-to-a-previous-block) of side two. Encode each matrix in row-major order, first block low. Down the hexadecimal masks b3, 33, 23 its five-set words are 61, 244, 61. The first word is still legal at 33. Add a singleton permission, using the old report whenever possible and otherwise the singleton. When the singleton is enabled at 33 retain word 61 instead. The chain 1b3, 133, 033, 023 now gives 61, 61, 244, 61 before extension, still just three runs. The [checker](../experiments/check_two_slices_of_the_nineteenth_hall_run.py) validates all 512 raw inputs on side five. The global maximum increases from six to seven. Crossing the slices at a voluntary change did not by itself furnish that increase.

## What the two top reports must do

Write $L(x,y,z)$ for the greatest positive run count starting at masks $x,y$ with switch $z$ and descending in any coordinates. It cannot increase under restriction and drops strictly if the report changes. Write $v$ for the earlier local deletion price. Let $F$ be full, $`P_e`$ a puncture, $D$ a double with two aligned holes, and $T$ a collinear triple of holes. They have prices $8,7,6,6$. The inherited [price and continuation lemmas](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md#setup-and-inherited-bounds) give

```math
L(x,y,z)\ \ge\ v(x)+v(y)+z+[\text{at least one of the masks is of type }F,D,T].
```

Use the following three stronger facts.

* At any two doubles the [rooted result](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md) gives $`L(D,E,z)\ge14+z`$. For $z=0,1$ use the [corrected local prices](every-independent-permission-after-two-rooted-hall-blocks.md#price-the-internal-permission-on-the-actual-masks). The original full-cone embedding of 0800 in 589f0051 fails at a zero mask. The six lifted masks and the two local rules suffice for both bounds used here. Permute rows and columns and transpose on the extracted local games to put both doubles in the proved orientation.
* At three collinear single punctures against any fixed companion of total price $K$, the levels cannot all be $7+K$. At equality an extracted local report would survive every additional hole aligned with the first, by the double floor. Hence it avoids both endpoints of the first hole. The [joint deletion argument](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md#three-connected-cheap-punctures-cannot-coexist) through companion price zero proves the exclusion.
* Doubles are linked if distinct and their intersection still has price six. Each double has its own distinct favorite, the unique report legal at every price-six restriction of that double.

**Two linked doubles against a triple.** For linked $D,D'$ and three collinear holes $e$, the six levels at $`(d,P_e,z)`$, $`d\in\{D,D'\}`$, cannot all be at most $14+z$. Otherwise all six meet their floors. In each row the three reports agree through the double-double intersections. A report in the punctured block would have to avoid both endpoints of all three holes by considering every further aligned deletion. Only four of eight vertices remain. The two row reports agree as well, since disagreement makes all three punctures against $`D\cap D'`$ cheap. A common report in the double block would be each double's favorite, since losing it on a price-six restriction also makes three punctures cheap. The favorites differ. A common singleton would give the same six caps with $z=0$ on deleting it, where this last choice is unavailable.

**Two linked doubles against the full block.** The levels at $(D,F,z)$ and $(D',F,z)$ cannot both be at most $15+z$. Every price-six restriction in the first coordinate then has exactly this level, giving a common report. It cannot be from the first block by the distinct favorites. A singleton reduces the claim to $z=0$. A report in the full block uses at least three collinear cells, so deleting any one of these gives the six caps just excluded.

Suppose now $`L(F,F,1)\le18`$. A top singleton would leave at most 17 on two free blocks when deleted, impossible. Name the top block A and its required rectangle $W$. At $`(P_e,F,1)`$ for every $`e\in W`$ the level is exactly 17. On each collinear triple the replies agree, since variation yields two different pairs of unequal replies and hence two linked doubles of level at most 16 against $F$. An A reply common to a triple likewise gives at least two linked doubles at this cap by the [triple and local word observation](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md#when-both-blocks-have-holes). For a four-cell rectangle the triples overlap. For a six-cell rectangle different replies on the two parallel triples would give three linked perpendicular doubles at the forbidden cap. Thus there is a single common reply on all of $W$.

If that reply were the singleton, switching it off would leave level at most 16 on every puncture in $W$ against $F$. Use the initial A report wherever $W$ is intact and this switch-off selector elsewhere. A descending chain uses the initial report for at most one run before reaching a mask below such a puncture. This would give a selector on two free blocks of at most 17 runs, even if the original switch-off selector had a different top word. Thus the common reply must be in B, with rectangle $V$. Every positive point missing a cell of each rectangle is now capped at **16** in both switch settings.

## The two residual slices

Restrict to masks missing at least one of three collinear cells in each rectangle. Normalize both triples to rows zero through two of column zero. Use the [earlier residual face](eighteen-hall-runs-when-either-block-can-be-revisited.md#necessary-continuation-tests), with three single punctures, fifteen doubles, thirteen triples and eighteen squares of holes on each axis, omitting square-square pairs. All descending continuations remain in the original residual problem, so its lower bounds hold at these 2,077 points on each slice.

If the nine single-single tops with $z=1$ all choose the singleton, switching off gives levels at most 15 everywhere in the common face. This is precisely the impossible case in the earlier residual refutation. Hence one of the nine tops has a local report. Put that point first on both axes and its report in A. Permuting the other two designated rows and the other three columns of A leaves 13 possible representatives, as in the earlier proof. These operations need preserve only the common face. They impose no equivariance on the selector.

Use Boolean thresholds $`[L\le k]`$ for the possible levels from $13+z$ through 16 with the floors above. One may raise the nine switch-on top levels to 16 since they are maximal. For each included comparison of a point $u$ and a lower point $v$, require

```math
L(u)\le k\ \Longrightarrow\ L(v)\le k,\qquad
L(u)\le k\lt L(v)+1\ \Longrightarrow\ w(u)=w(v).
```

Include the adjacent levels along either retained mask axis and the switch deletion at each fixed input. A report uses one of three tags and eight local bits, of which at least five are set. Missing permissions in the tagged block forbid simultaneous selection of their endpoints. A true singleton report can always take a constant eight-bit padding of ones. The encoding allows any such padding meeting the cardinality bound. At a single puncture against a square enforce endpoint avoidance for a cheap local report and forbid a cheap triple. Both follow from the second fact above.

Run `python3 -Bu experiments/check_two_slices_of_the_nineteenth_hall_run.py` with CaDiCaL 2.1.2 from Lean 4.19.0 or set `CADICAL` to its path. Without the switch comparisons, two separate tables survive. The tested pair fails 477 switch comparisons. With them the formula has 55,267 variables and 1,479,681 clauses. The [independent positive-hint checker](../experiments/check_three_inversions_for_optional_joint_certificates.py) verified 145,038 RUP additions with 3,215,880 antecedents through the empty clause. The input SHA-256 is `aa22d59022cec7b43e84a27d478cf9c6c98d2cff0aa47afe1992bbcdb8518355`. Thus no cap of 18 is possible on the full product.

Prioritizing the two [nine-run selectors](checking-positive-only-side-four-hall-witnesses-on-the-whole-permission-lattice.md) before the singleton attains 19. The existing sum of rank thresholds and positive live bit give five shared NOTs, and four cannot allow 19 constant runs of an equal-size witness. This proves the statement for one independent permission. Iteration to fifteen would cross 32 runs, but the two-slice calculation alone gives no such iteration. The underlying graphs still admit ordinary polynomial matching and no unrestricted lower bound follows.

## The two reports at the last change

The [nine-per-shore replay](../experiments/check_the_nineteenth_hall_run_on_nine_per_shore.py) runs the [earlier emitter](../experiments/check_the_seventeenth_hall_run_on_eleven_per_shore.py) with both full diagonal masks. The 33-input program uses 47,511 entries and five shared NOTs, or 48,231 entries including the opposite bits on positives. Both outputs vanish on negatives. The interpreter checked 131,348 cases including each isolated diagonal in full, plus a chain attaining 19.

On this chain the final change deletes cross edge $(6,14)$ while the switch stays enabled. The input masks in decimal change from $(0,823,1)$ to $(0,311,1)$. The hexadecimal ten-sets are 7f70 and 3ff00. With two isolates, each 1,917,210-bit completion passes all 4,920,896 original clauses on its own input. The preceding word fails precisely one-based clause 4,920,232 after deletion. The five NOTs price the named vertex output. Filling and scoring the physical words is a separate operation.
