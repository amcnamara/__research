# Two physical holes for the same Hall vote

**The two voting exits are compatible on the requested pair of boxes.** Their exceptions must exchange the two favorites. Either order admits a complete table on all restrictions keeping the price fixed. This leaves the five-block optimum between 27 and 28.

Use the [five-block opening](a-majority-after-the-last-of-five-hall-squares.md) on the two cliques of size fifteen. With first mask 485 use majority zero, with 500 majority one. Each first mask has price three. The next three blocks vote. The last supplies a free bit. In the [earlier eight-profile comparison](two-returns-to-a-live-first-hall-block.md#a-majority-forbids-a-common-departure-to-the-nonvoter) each adverse majority has height at most 20 under a proposed cap of 27. Its floor is 19 and at least seven actual sixteen-sets agree.

## Only two orders

Designate the first voter. Write $A,B$ for the two single holes giving the majority vote there and $C$ for one opposing hole aligned with both. The other voters and the free bit use $P=510$ and $Q=509$. Fix the adverse majority and use either $A,C$ or $B,C$ as the designated choices. This gives two sets of eight profiles. Their two shared inputs have $C$, both other voters in the majority, and either free bit.

Suppose the designated voter supplies the common answer in **both** boxes. By the seven-profile test those answers must be the majority favorites $U,V$. The unique survivor through every price-four restriction of each majority puncture is a local four-set even when surplus choices are allowed. All twelve outside names are therefore forced. These are different original reports.

Each common answer must occur at least once among the two shared inputs. Hence one uses $U$, the other $V$. Their common restriction at free mask 508 must have level 19 by the change cost and the floor. [Lean](../lean/HallVoteExceptions.lean) checks these two consequences from the stated premises. At trust zero on Lean 4.19, `opposite` is axiom-free and `meet` uses propext, Classical.choice and Quot.sound.

## Attainment

Here the holes are zero-based indices into the nine row-major permissions. The local answers are decimal six-bit words in the designated voter. Write $W$ for the favorite at $C$.

| First mask | Holes at $A,B$ | Hole at $C$ | $U,V$ | $W$ |
|---|---|---|---|---|
| 485 | 0, 4 | 1 | 54, 45 | 46 |
| 485 | 0, 4 | 3 | 54, 45 | 53 |
| 500 | 1, 3 | 0 | 46, 53 | 54 |
| 500 | 1, 3 | 4 | 46, 53 | 45 |

On every restriction preserving all five prices, let $h$ be the designated voter's mask and $d$ the free mask. Order $P,Q$ either way and associate the first with $U$ and the second with $V$.

* Outside the restrictions of $C$, exactly one of $A,B$ contains $h$. Use its favorite at level 20.
* Under $C$, if exactly one of $P,Q$ contains $d$ and the corresponding favorite remains legal at $h$, use it at level 20. Otherwise use $W$ at level 19.

A free choice can become ambiguous as permissions are removed. It cannot reverse itself. At a price-four intersection with $C$ only the corresponding majority favorite survives among $U,V$. Thus a drop from the first case cannot exchange one level-20 answer for another. The fallback remains available throughout the restrictions of $C$.

[Direct check](../experiments/check_two_holes_for_a_common_hall_voter.py) verifies all four rows under both orders, separately. Each uses 6,525 original sixteen-sets, 2,800 of each higher word and 925 of the lower one. All 78,489 comparable pairs including equality pass. Of 8,190 changes, 5,598 are voluntary. The checker also verifies the transition from first mask 493 or 508 respectively. Run it with Python and assertions enabled.

The eight tables are separate witnesses. Further progress requires consistency across different choices at the other voters or across first masks of lower price. No full product upper bound follows.
