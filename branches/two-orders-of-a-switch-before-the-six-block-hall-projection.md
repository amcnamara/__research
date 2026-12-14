# Two orders of a switch before the six-block Hall projection

**A common switched answer on mixed intersections need not yield the terminal equality used for six free blocks.** The two sets of high assignments on one triple can be disjoint. Even granting a free choice between the ordinary answers at each paid endpoint, the equality can fail on all eight assignments. A second triple excludes the particular comparison table.

On the [ordered host](a-sixth-shared-inversion-on-six-free-hall-blocks.md) append one freely switchable diagonal cell after the six side-three blocks. The two shores now have size nineteen. Below the diagonal all cross permissions are present, above it all are absent. On positive inputs name a twenty-clique. No negative answer is constrained in the lower bound.

The disabled layer alone gives a lower bound of 33 positive runs. For an upper bound use the old six-block selector whenever possible, followed by the singleton when needed. This gives 34 and can return zero on negatives. Both bounds require the same six shared NOT gates by the [positive threshold decoder](a-common-switch-on-three-hall-blocks.md#checks-and-cost). The issue here is exact run count.

## Which comparison transfers

Use $+$ for the enabled layer, $-$ for disabled and $S$ for the switch report. Extract the active block and local four-set in a fixed order, or $S$. Let $L$ measure positive runs from an input. A restriction cannot raise $L$ and a change strictly lowers it even if the old names remain available.

Grant the following particular opening under an attempted cap of 33. This is a test of the transfer after an ordinary sixth loss. It leaves openings using $S$ earlier unexamined. Use $P=510$, $Q=509$, $D=508$ and $F=511$. Take the thirty binary prefixes outside the four initial $P$ exception, with sixth block full. Assume their enabled heights are at most 28. Use an ordinary sixth-block report $H$ lost at either puncture. A prefix is paid if the height is at most 27 or its answer is $H$. Require some setting of every position pair to have only paid retained extensions. Thus each paid terminal has enabled height at most 27.

At the input $a=(D,D,D,D,D,F)$ the respective floors including the full-block bonus are 27 and 26. On a test with both paid and unpaid extensions the earlier meet $r$ of the two prefixes has enabled height at most 27. This is [the mixed comparison](a-sixth-shared-inversion-on-six-free-hall-blocks.md#a-common-name-at-the-earlier-intersection). If the answer at $a^+$ is $S$, then $r^+$ reads $S$ too. Removing the switch gives $`L(r^-)\le26`$. Consequently the ordinary answer at $a^-$ is compulsory on any test $t^-$ below $r^-$ with $`L(t^-)\ge26`$.

For each paid extension use the enabled answer if ordinary and otherwise the disabled answer at the **same six masks**. For each unpaid extension apply this same prescription at $a$. A test with no paid extensions needs no legality guard. On other tests the following conditions suffice.

* If $`L(t^+)\ge27`$ and the test reads an ordinary answer, every paid enabled endpoint above it has height 27 and that answer. The mixed comparison gives the same ordinary virtual answer if needed.
* If $`L(t^+)\ge27`$ and the test reads $S$, each paid enabled endpoint has height 27 and loses $S$ on disabling. **Require also** $`L(t^-)\ge26`$. Now every corresponding disabled endpoint equals the disabled test in height and answer. In a mixed test the same argument applies to $r$ and $a$.

Hence two such assignments per triple and per guarded loss test would reproduce the [finite contradiction](a-sixth-shared-inversion-on-six-free-hall-blocks.md#finite-contradiction). The [previous descent with companions](a-restricted-descent-before-six-free-hall-blocks.md#which-settings-must-survive-a-deletion) gives high assignments within each layer. A singleton has a unique loss to zero and obeys the same direct and earlier deletion law. Separate bounds do not supply the simultaneous condition by the comparisons below.

## An explicit comparison on the original bits

[The checker](../experiments/check_one_switch_before_the_six_block_hall_projection.py) uses every retained partial prefix with the sixth block full, all sixty binary terminals, their final double deletions and the partial tests specified below. Each enabled entry has its disabled twin. These are proposed levels on a suborder. The full-product heights need not take these values.

The ordinary answers are canonical lifts. In block six take $H=57$, $`L_0=54`$, $R=46$. In block one use $U=54$ and $V=46$. Write $C=U$ when a binary prefix starts with $P$, and $C=V$ otherwise.

The sole unpaid prefix is $x=(P,P,P,Q,P)$. On the full last block use these entries.

| Prefix | Enabled | Disabled |
|---|---|---|
| $x$ | 28, $S$ | 27, $R$ |
| Any proper restriction of $x$ in the list | 27, $S$ | 26, $R$ |
| Other binary prefix | 28, $H$ | 28, $H$ |
| Other partial prefix | 28, $H$ | 27, $H$ |

In particular $a$ and the earlier meet with neighbor $(P,P,P,Q,Q)$ have the same pair of entries. Fixing any two prefix coordinates at $Q$ gives an enabled level-28 witness to the pair condition.

| Sixth mask and prefix | Enabled | Disabled |
|---|---|---|
| $P$, binary | 27, $S$ | 26, $C$ |
| $P$, partial | 27, $S$ | 25, $`L_0`$ |
| $Q$, paid binary | 27, $C$ | 27, $C$ |
| $Q$, otherwise | 26, $R$ | 26, $R$ |
| $D$, any | 26, $R$ | 25, $`L_0`$ |

Every report on all 774 inputs was checked against its actual cross permissions. All 21,924 comparisons including equality passed, with 5,030 voluntary changes. For each of 29 paid prefixes and either last puncture, verify both deletion orders. For example at $P$, disabling first keeps $H$ at 28 and then changes to $C$ at 26. Puncturing first goes through $S$ at 27 before the same $C$.

Vary positions 2, 3 and 6. Hold the others at $D$, or set position 4 to $Q$ instead. In each test the four assignments ending at $P$ have levels $(27,25)$ and those ending at $Q$ have $(26,26)$. There are four high settings in each layer, with none high in both. At **each** assignment there are paid extensions starting at both first punctures. At $P$ the only ordinary option from either layer is $C$ after disabling. At $Q$ both choices are $C$. Therefore both $U$ and $V$ are compulsory across the paid extensions of every assignment. These words even have different classes in the previous three-test compression. No unpaid substitution can restore equality.

## What rules this example out

In the disabled layer instead vary 2, 3 and 4 with positions 1 and 5 at $D$ and position 6 at $P$. A level of at least 26 would require all paid extensions to agree since their disabled levels are 26. Only the all-$`P`$ assignment passes this comparison. The other seven have both first symbols. The [seven-assignment bound](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates) requires at least two. A future comparison must link distinct triples in the two layers, or find a stronger invariant before the last puncture.

Run the checker with Python and assertions enabled. [HallSwitchAcrossLayers.lean](../lean/HallSwitchAcrossLayers.lean) checks the transfer for a common high test and the forced discrepancy between paid labels with Lean 4.19 at trust zero. The first three declarations use propext, Classical.choice and Quot.sound. The incompatibility declaration uses no axioms. Level and mask premises are separate. The 33 versus 34 problem stays open.
