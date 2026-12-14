# Extending a given graph cover to every scattered coordinate

December 14, 2026. On the [generated two-layer kernels](certifying-linear-check-support-at-both-demand-primes.md), suppose two received words, one at each prime, cover every graph edge **after projecting to the old symbols**. The raw words can share zeros. There is a deterministic polynomial procedure returning two complete kernel words covering every physical coordinate. It preserves every measured graph symbol, including its scale, and permits both original padding scalars to be zero.

Use the [named interval](restoring-old-demand-zeros-when-graph-coordinates-are-scattered.md) of `9b02badcb`. At each prime $q$ supply the public parameters, check matrix $`H_q`$, and the unordered physical sets of $`2k-1`$ consecutive old-zero pads starting at a multiple of $`q^3`$, each with its evaluation index. Use the same physical permutation in the two arms with arbitrary separate signs. Only the interval and public construction give address information. The extension needs no original coordinate signs or evaluation multipliers.

## The linear solve and the local repairs

Work at one prime. Recover the block sets and the linear old readings using the named interval. A reading in an active block is its old symbol times a fixed nonzero factor. A column of $`H_q`$ that is identically zero gives an individually free unit. These units are private. Their assigned block numbers can be wrong. Every other coordinate has the correct owner.

Prescribe the measured graph values of the given word. At the first padding block on the scalar side, keep its measured value if nonzero and prescribe one otherwise. Solve by elimination in the kernel subject to those readings and zero on all sets assigned to the old-zero pads. The old graph part and one independent padding scalar give a solution by themselves, since each active old symbol repeats throughout its block up to signs. Zero any misplaced free units as needed. This does not change a reading. In any solution reset every free unit to zero for the argument. The named interval now vanishes on its true sites. Interpolation kills both evaluation messages, leaving only old terms and independent private adjustments.

For each set $S$ with a nonzero measured value, enumerate the kernel of the restriction of $`H_q`$ to columns in $S$. Add the first word making the current solution nonzero on every nonfree site of $S$. This works for two reasons.

* Every candidate adjustment is private. Clear its free units and the remaining support lies in a single true block. At the other named pads both evaluations vanish. Interpolation still applies after losing one pad. A nonzero old word activates at least eleven blocks and cannot be canceled by private rows there, by the [shortening bound](restoring-old-demand-zeros-when-graph-coordinates-are-scattered.md#detecting-the-private-subspace-without-a-grouping).
* A successful candidate exists. On the true block write the solution as $`c b+x`$, where $`c\ne0`$, $b$ is the unknown full-support sign vector and $x$ is private. Subtract $x$ using zero in all individually free positions. Dropping those entries preserves membership in the kernel and puts the adjustment inside the recovered set.

The sets are disjoint. Fill **every** free unit with one at the end. One block costs at most $`q^m`$ trials with polynomial work per trial, polynomial because $`m=4000\lceil\log_2(D+1)\rceil`$ for $D$ blocks. The cost is per block, with no product over choices in different blocks. The [implementation](../experiments/extending_graph_readings_to_scattered_physical_words.py) enumerates only the computed local nullspace.

A position free on either arm is now covered. Otherwise its two owners agree. The graph hypothesis covers graph blocks, and the two nonzero scalars cover the complementary padding classes. Thus every position is covered by one of the repaired words. Check all rows of both original matrices, the unchanged readings and the coordinatewise disjunction. A failed graph premise for the given words does not decide existence of another pair.

## Checks on received words

The [checker](../experiments/check_full_words_for_scattered_projected_covers.py) takes all old coefficient choices with sampled nuisance terms. On the [small triangle](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md) the physical blocks and projection are supplied because eight pads are too few for the interval proof. On the four-clique the two check matrices have 360 columns each, in a shared permutation from seed 280441. Each arm gets eleven named pads of ten positions each. The last layout changes the quinary local space to a unit.

| Layout | Graph covers | Both input scalars zero | Raw covers | After linear solve alone | After repairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Triangle | 2,730 | 182 | 1 | 0 | 2,730 |
| Four-clique | 32,760 | 2,184 | 0 | 0 | 32,760 |
| Four-clique with unit | 32,760 | 2,184 | 0 | 0 | 32,760 |

Even requiring the original padding scalars to cover leaves 1,456 triangle pairs of which just one already covers. The first miss shares 23 raw zeros. The corresponding two larger trials have 17,472 such pairs each and first misses of 24 and 26. In the unit trial 24 of 36 free sites were assigned to a different block. At most 42 local trials in total were needed for any one arm word in these reduced controls.

The clean `76c17eb99` replay checked 1,564 complete arm words against 390,184 received row instances and 68,250 paired outputs over 24,002,160 coordinate positions by zero masks. The earlier anonymous-pad regression also passed. The [Lean file](../lean/ScatteredOldCoverLift.lean) at `e0d179822` checks local existence and the final coverage implication, with Lean 4.19.0 and Mathlib `c44e0c8ee` at trust zero and warnings as errors. Acquisition and interpolation use the cited mathematical proofs. The output is a pair of kernel words given an old graph cover. Finding that cover and lifting through a subsequent literal encoding are separate tasks.
