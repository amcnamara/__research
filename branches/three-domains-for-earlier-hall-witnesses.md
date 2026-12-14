# Three domains for earlier Hall witnesses

December 13 UTC · Family 040 · [All raw menus and tests](../experiments/check_closed_masks_for_six_ordered_hall_blocks.py) · [Lean product obstruction](../lean/SeparatingThreeEarlierHallMasks.lean)

The [six-block descent](a-restricted-descent-before-six-free-hall-blocks.md) survives all 512 initial masks and all overfull answers. Its simultaneous loss rule can also be applied with both current and earlier settings drawn from the **same** domain, chosen once at the beginning of the cube argument. Three such domains suffice and are necessary. Each has 500 masks, the maximum possible. For $h$ companions precisely $3^h$ domains cover all starting tuples, even if domains may couple coordinates.

There is a different answer when every possible earlier setting through the initial mask must be handled. Then the full mask requires exactly five extra values available as earlier destinations outside the recurrent set. All proper initial masks need zero. This distinction concerns certificates for the descent. The [first three losses](a-common-switch-on-three-hall-blocks.md#the-first-three-losses) still earn a lower bound of 32 runs on six full side-three blocks. They do not earn 33 by this test.

## Reconstructing the local problem

Number the nine unreversed positive permissions from bit zero in row order. The six report bits use rows first. A local report of at least four names is legal if all its cross pairs are present. There are 672 exact four-set occurrences, 48 five-set occurrences and one six-set occurrence over all masks. For an empty menu set $p(x)=0$. Otherwise minimize over legal $w$ the value

```math
 1+\max_{a\subseteq x,\ w\text{ illegal at }a}p(a).
```

This all-submask definition gives a monotone price. For any smaller input, an optimizing report at the larger one either remains legal with fewer adversary options or is lost at the smaller input itself. Since any loss deletes a required permission, its price is at most that of the corresponding single deletion. This recovers the single-deletion value. Larger reports add loss options compared to each contained four-set. The numbers at prices zero through five are 247, 96, 81, 60, 27 and 1.

Write $D(x,w)$ for the legal submask moves losing $w$ at exactly one price unit. The comparison is simultaneous. Choose $`a\in D(x,w)`$ **before** seeing any earlier $`y\supseteq x`$ with $`p(y)\le p(x)+1`$. For each tested $y$ separately one must be able to choose $`b\in D(y,w)`$ with $`a\subseteq b`$. Equal prices matter in products. Direct moves must permit iteration.

For example $D(504,46)$ consists of 248, 440, 472 and 496. Earlier 505 permits only 248 and 472. Earlier 508 permits only 440 and 496. At initial 508 the first earlier setting cannot occur, and report 39 at 508 can only move to 504. At initial 511 the two earlier settings exclude 504 as a current mask.

## Every earlier submask through a fixed root

Fix $g$. Begin with all submasks of $g$ as the candidate current set $C$. Simultaneously delete every $`x\in C`$ with some legal report lacking a direct move back into $C$ compatible with every earlier $y$ through $g$. For the parent's rule permit every $b$ through $g$. For the more restrictive variant permit only $`b\in C\cup B`$ for a fixed exceptional set $B$. The tested earlier settings $y$ do not shrink. Decreasing $C$ cannot restore a deleted option, so this computes the greatest possible current set by finite descent.

With arbitrary earlier destinations, all 512 roots survive. There are 19,605 current settings in total, with 6,117 exact and 85 surplus reports requiring 21,192 and 121 earlier comparisons respectively. A separate comparison with `reach` at `b53bd176` matched every individual set. With $B$ empty, 19,433 settings remain and **only root 511 fails**. Both fixed points are unchanged by excluding surplus reports.

Here is the exceptional-set calculation for 511. Use the six rectangular masks obtained by blanking one row or column. None can be current, by the 504 example under the row, column and transposition symmetries. The following are small exhaustive checks in `root_tests`.

* Forbid just two of the three blank-row masks as earlier destinations, allowing all other masks. Each of the three choices loses 511. The same holds for columns. Success therefore requires two rectangles of each kind.
* With four exceptions this leaves nine possible choices. Each gives 428 current masks and loses 511. Every choice of five rectangles gives 452 current masks including 511. All six give 488.

The first step grants all nonrectangular choices, so a different four-element exception list cannot do better.

## Closing both roles inside one domain

Now require $x,y,a,b$ all to lie in one fixed family $F$ and test only earlier $y$ in $F$. Call such a family closed when the simultaneous rule works at every member. This is the [original stability condition](../lean/DescendingHallCompanions.lean) on the induced game. At the start of the cube test every corner is directly covered, so there is no inherited earlier input to admit. When a corner has no incident high edge, its new earlier certificate is the current mask. A directly covered high endpoint stays direct under the common loss. An earlier certificate at a high endpoint is transported to its own $b$ within $F$. This is why the quantifier on $y$ can change here. An assertion about an arbitrary preexisting collection of outside certificates would still need the earlier test.

Each of the six rectangles has three extensions by a single edge into its empty row or column. These 18 masks are distinct. Keep all other 494 masks and choose **one** extension in each triple. The direct finite check `families` tests all $3^6=729$ choices. For every retained mask and every raw report it takes all losing submasks of one less price, filters them to the chosen family, and requires a single surviving move supported by every retained earlier mask. All 729 families pass. Taking the first, second or third extension throughout gives three covering families.

To see optimality use rectangle 63 and its extensions 127, 191 and 319. At those extensions the reports 15, 23 and 39 respectively force the sole one-unit destination 63. The following table lists every possible current move at 63 compatible with each earlier setting separately, even granting all possible earlier destinations.

| Earlier pair | Report at 63 | Supported by first | Supported by second |
|---|---:|---|---|
| 127, 191 | 27 | 47, 61 | 55, 62 |
| 127, 319 | 43 | 31, 59 | 55, 62 |
| 191, 319 | 51 | 31, 59 | 47, 61 |

No closed family can contain two extensions of the same rectangle. Apply symmetry to all six triples. This gives the size bound $512-12=500$ and the cover bound three.

### Arbitrary products and real names

With $h$ independent companions, add prices and tag each report by its block. A direct loss changes only the selected factor. For an earlier tuple the selected factor gains at most one unit by monotonicity in every other factor. Apply the local rule and leave the other earlier coordinates unchanged. This proves the product upper bound of $3^h$ choices of closed domain.

For the lower bound consider all $3^h$ initial tuples made of 127, 191 and 319. Each of these masks and 63 loses price at every proper restriction. Thus a one-unit loss required in one factor must leave every other factor unchanged on these tuples, even after some positions have been reset to 63. If a closed domain contains two distinct initial tuples, select a coordinate in which they differ. Reset every other coordinate in each tuple by its forced report. Resetting the last coordinate as well supplies the common current tuple. The table forbids keeping both earlier tuples on this one axis. So a closed domain covers at most one of the initial tuples. This uses no product assumption on a domain. The Lean declaration `SeparatingThreeEarlierHallMasks.distinctDomains` proves injectivity from the coordinate reset and single-axis incompatibility premises. The mask table and reduction to those premises are separate.

The [ordered block extraction](hall-witness-switches-on-ordered-triangular-block-hosts.md) keeps the tag and first four local names. Every extracted change costs a real change, even when the previous report is still legal. As a direct check use three masks 510 followed by $(63,95,95)$ at side eighteen. On zero-based names take 9, 10, 12 through 17 and 19 through 29. These nineteen vertices include five in block three, counting blocks from zero, and extract report 27. They work at both earlier tuples below, each one unit dearer.

| Current tuple | Chosen direct loss | Earlier tuple | Earlier loss |
|---|---|---|---|
| 63, 95, 95 | 47, 95, 95 | 127, 95, 95 | 111, 95, 95 |
| 63, 95, 95 | 47, 95, 95 | 63, 127, 95 | 47, 127, 95 |

All three losses invalidate the original nineteen names. At the current tuple the different first-block report 54 has a valid completion while the original remains legal. The argument never requires voluntary changes to be postponed.

## How much this earns

Grant the [covered-cube geometry](a-common-switch-on-three-hall-blocks.md#reading-one-companion-answer). At a fixed companion tuple $x$, if all eight puncture corners lie within one of the sum of prices, they are directly covered. Choose the domains for this $x$. A common companion answer is forced, then the closed rule preserves coverage while lowering total companion price. At zero no such answer exists. Some corner therefore costs at least $14+p(x)$. The first three losses from full blocks retain a simultaneous cap on their aligned alternatives. If a companion is paid during that preliminary descent, choose domains anew at the eventual cube. Its eight corners start direct. This yields $17+p(x)$ for the three full blocks with their initial companions. Three other full blocks give $17+15=32$. The paired construction gives 33. The gap concerns five versus six shared NOT gates for the named witness on this ordered host, with arbitrary behavior on negative inputs.

```sh
python3 -B experiments/check_closed_masks_for_six_ordered_hall_blocks.py
lean --trust=0 -DwarningAsError=true lean/SeparatingThreeEarlierHallMasks.lean
```

The clean Lean 4.19.0 build reports only `propext` and `Quot.sound`. The Python check uses raw row and column subsets and no retained-mask input. No six-block table enumeration or unrestricted complexity separation is asserted.
