# Two returns to a live first Hall block

**Both late departures fit one 27-level table on the shared inputs.** Continuing the table to a single extra mask fails. More generally, under either adverse majority at most one of eight profiles can escape into the nonvoting block at a tight first mask. This leaves an exit through one of the voters possible.

Use the [five ordered three-by-three blocks](a-majority-after-the-last-of-five-hall-squares.md). Each report is a sixteen-set on the thirty named vertices. A positive report has one active block, its tag, with at least four local names. Deleting permissions gives a smaller input. The height counts runs of identical reports on a longest positive chain from the given input. It is at least the sum of the local dynamic prices, and a change costs one even when voluntary. No demand is made of a negative report.

## The same remaining four blocks

Keep the published opening on the top two prices. The first mask can now also be **any submask** of 485 or 500. Each remaining mask is 510, 509 or their intersection 508, representing zero, one or an erased bit. Use the majority of the first three such bits when two agree. Also allow the last four blocks to be erased together. We compare all restrictions within this domain, without prescribing intermediate answers outside it.

The [checker](../experiments/check_returning_to_the_first_live_block_of_five_hall_squares.py) returns the following local words with the usual canonical lift. It uses the first block unless a departure is indicated. The two alternatives in a row are ordered by the condition in that row.

| First mask | Condition | Level and word if true | Otherwise |
|---|---|---|---|
| 485 or 500 | vote one at 485 or vote zero at 500 | 21, 60 | 20, 39 |
| price two with 39 legal | always | 20, 39 | |
| 453 or 496 | vote one at 453 or vote zero at 496 | 20, 60 | 19, 60 |
| 325 or 432 | vote one at 325 or vote zero at 432 | 19, depart | 18, depart |
| other price one | always | 19, unique four-set | |
| price zero | always | 18, depart | |

Every departure chooses 54 in block five. After all four other blocks vanish, take the first legal local four-set in increasing order with level fifteen minus its zero-based index among all fifteen. The order of priorities ensures the required strict drop on a changed report, and removing permissions cannot make an earlier report become legal. Restrict to positive inputs throughout.

For either vote, start at full permissions and successively lose the five opening squares, first at 509 and then at the four prescribed punctures 510 or 509. Here are the two continuations with the other four blocks held fixed.

| Vote | First masks after the squares | Local reports |
|---|---|---|
| Zero | 509, 493, 485, 453, 325 | 54, 46, 39, 60, depart |
| One | 509, 508, 500, 496, 432 | 45, 46, 39, 60, depart |

Each deletion disables the preceding answer. The last first mask still has a report, 45 at 325 or 54 at 432. Erase the first block and the same four remaining blocks keep the same sixteen-set at level 18. Erase those four instead and the selector must return to the first block. This comparison realizes both departures on the same 81 settings, including restrictions common to the two branches.

The verifier checks 10,095 actual sixteen-sets and 1,711,100 comparable pairs including equality, with 1,216,834 changes. It verifies 1,488 tests varying three of the four remaining blocks at a fixed first mask. In 84 tests just two corners attain the required extra two levels. These labels are upper allowances for the comparison and include the necessary projected lower bounds. The actual heights on the full product are unknown.

## A majority forbids a common departure to the nonvoter

Fix any first mask $g$ and let $B=16+p(g)$ be the floor. Take the four binary voting triples with a specified majority, each combined with either of the two choices for the nonvoter. Suppose the eight true heights are at most $B+1$. Then **at least seven original reports coincide and their tag is not the nonvoter**.

Intersect pairs of the eight inputs. Their prices stay fixed. As in the [two-coordinate argument](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates), all intersections attaining the floor agree where they both keep a single puncture. Otherwise intersect all coordinates except one on which they disagree, giving opposite aligned punctures both at the floor with identical companions. This violates the [aligned-pair lower bound](overlapping-cubes-force-the-seventeenth-run-on-three-free-hall-blocks.md#the-positive-permission-problem).

Choose a binary orientation extending all those agreements. Two profiles departing from it at the same position have intersection above the floor. The common upper allowance forces exact equality of their whole reports, including any surplus names. All four profiles differing at the last bit consequently agree. Every voting triple different from the oriented triple shares a departure with its own copy at the other last bit. This proves equality except possibly at the orientation itself.

For each value of the last bit, at least three members of the common group retain that value. If their tag were the last block, lose the common local answer there while keeping price four. Even two of the resulting inputs would then attain the floor despite differing in a voting position, again impossible by intersecting the others. Thus the answer must survive every price-four restriction at both 510 and 509. The only survivors, including overfull options, are respectively 54 and 46. They differ. The same argument shows that a voting tag must be the favorite of the majority bit and the single exceptional profile must hold its opposite bit there.

[HallVoteDepartures.lean](../lean/HallVoteDepartures.lean) checks the agreement and last-tag implication from the floor comparisons and favorite premise with Lean 4.19 at trust zero. Both declarations use propext. The direct check considers all 32 choices of majority and orientation.

## Where the continuation fails

Already **485 under vote zero and 500 under vote one** satisfy the hypothesis in any 27-run completion of the original opening. Seven changes leave height at most 20 against floor 19. This conclusion uses no lower-price policy. If the displayed first-block choices through the next loss are kept, the same test applies at 325 and 432. Nine changes leave 18 against 17.

For a concrete failure at 325 take the first two votes zero, vary the third and put 509 last. At 432 take the first two votes one instead. In both pairs the returned nonvoter's 54 disappears at the further restriction 493. Both successors would attain floor 17, which the two alternative third votes disallow. Thus choose a different lower policy before claiming a full extension. In particular the fifth-block exits alone cannot settle 27 versus 28, or the separate question of adding five independently deletable permissions.
