# A common ordinary Hall answer and its opposite loss

**Suppose the six chosen live replies are the same ordinary answer. Every guard losing it forces switch labels on its source half except possibly at the antipode and one further terminal. The antipode must be retained.** This holds even when the source symbol is opposite the live choice in the guarded coordinate. A two-point row does occur in this geometry, but cannot be the entire switched part of that half.

## Which answers the argument uses

Grant the [mixed-payment opening and the earlier-intersection comparison](when-two-live-hall-names-force-the-switch.md#premises-and-notation). On six ordered side-three Hall blocks and a final singleton, a positive input asks for a named twenty-clique. Use the fixed extraction from every legal report including overfull ones. Negative outputs are free. Heights count runs, charging even voluntary changes. The binary punctures are $P=510$ and $Q=509$, with common double $D=508$. Retain the sixty strings avoiding the initial $PPPP$. At each pair of first-five positions some setting has all retained extensions paid. Payment is determined by those five symbols.

Write $A$ for the enabled label, actual on paid terminals, virtual from the five doubles and full sixth block on all unpaid ones. When this label is the switch $S$, use the ordinary disabled color $B$ from the same source. Grant [the two high-row tests](the-antipode-of-six-switched-hall-answers.md#two-types-of-label) including equality on virtual extensions, and [the paid switched witness](one-sided-hall-switches-and-the-eighteen-guard-families.md#the-constraint-on-a-more-general-opening) for each guard family. In particular at an enabled high all extensions agree on $A$, and a single paid extension makes this the actual answer. A wholly unpaid row retains equality while waiving the exclusion. Each test has at least two high rows in each layer.

Choose one live symbol $`b_i`$ at every position, with enabled height at least 26 when every other mask is $D$. Suppose all six give the identical extracted ordinary answer $W$, tagged at $j$. Then its four names are legal on $D$, by taking a live position other than $j$. In local bit order the losses are

| Four names as a bit mask | Losing guards |
|---|---|
| 30 | 502, 381 |
| 39 | 506 |
| 46, 58 | 502 |
| 54, 60 | 381 |

Fix any listed loss $g$, with source $a=P$ for 506 or 502 and $a=Q$ for 381. Work on the half with symbol $a$ in position $j$. Write $z$ for the six-symbol string opposite the chosen live symbols.

## A shared exceptional point

If $`a=b_j`$, the [compatible loss lemma](when-two-live-hall-names-force-the-switch.md#an-ordinary-live-answer-and-its-possible-loss) already forces $S$ except at most once. Otherwise, for each $i$ other than $j$, restrict to this half with symbol $`b_i`$ at $i$. The same lemma gives a common value except at most once on each slice. Any two slices share at least four retained points, hence have the same common value $U$.

For each $k$ other than $j$, choose a symbol $`d_k`$ with enabled height at least 26 when $j$ has mask $g$ and every remaining mask is $D$. Such a symbol exists by the aligned-pair bound. Prescribe $a$ at $j$, $`b_i`$ at $i$ and $`d_k`$ at $k$, allowing $i=k$ if consistent. Leave the other positions at $D$. Disagreement of the extensions caps this enabled height at 26. It is therefore exactly 26 with answer $W$, by comparison with the live input at $i$. Applying $g$ would lower it to at most 25, impossible above the chosen input at $k$. These extensions agree, and there are at least four of them, so their answer is $U$.

Every retained terminal of the half except $z$ has at least one live hit. Thus the only other possible exception avoids every $`d_k`$. The five choices are shared by all the slices.

## Why the common value must be the switch

Suppose $U$ ordinary. Some enabled high at the guard has a paid switched extension. Its entire retained row must carry $S$. Each nonempty guarded row has at least two extensions. Therefore both exceptions must be present, switched, and exactly that row. Among all signs and axes this leaves **128** placements on 80 distinct pairs of a live string and an axis. The first four symbols of $z$ have one $Q$, and the other exceptional point differs from $z$ only at position five or six.

Use the color $c$ of the guard, meaning the pair consisting of $j$ and the guard index. If the color of $U$ differs from $c$, replace every $S$ throughout the sixty terminals by $c$ and keep all ordinary colors. Every enabled high still passes its ordinary color test except possibly in the ten tests excluding $c$. In each of those tests at least six of eight rows miss both exceptions. Those rows are constant in the color of $U$ whenever nonempty and work even with payment. This supplies a forbidden [single ordinary coloring](a-sixth-shared-inversion-on-six-free-hall-blocks.md#finite-contradiction).

If $U$ has color $c$, an enabled high must lie entirely in the switched pair or miss it and be wholly unpaid. Check this necessary condition on each of the ten tests, including empty rows as allowable. For each row store a bit for each of the [4,886 maximal omissions](which-prefix-families-avoid-the-sixth-hall-loss.md) permitting that row. More omissions only relax the test. Accumulate bits occurring in at least two rows of the same test. For all 128 placements one test alone has no such bit. The number of individually decisive tests is one in 48 placements, three in 64 and ten in 16. This excludes the final ordinary possibility without fixing any other heights.

## A consequence for the disabled layer

If $z$ were omitted, choose the first losing guard of $W$ and give every ordinary terminal its color $c$, using $B$ wherever $A=S$. On a mixed disabled high the [shared-live-symbol graph](the-antipode-of-six-switched-hall-answers.md#the-split-at-a-missing-corner) is connected in this case. Two extensions sharing a live symbol differ in switch status. Restore the guard to its source and refine by that live symbol. Disagreement forces enabled height 26 with answer $W$. The disabled high below it therefore has exactly this answer. A mixed row has a paid extension since all unpaid labels agree. Hence every $B$ there has color $c$ and the guard exclusion holds.

Rows with switch labels only already pass by the disabled comparison. A wholly ordinary high would fail the new coloring only at that chosen guard. Yet its source half has at most one ordinary terminal because $z$ is absent. This is too few for a nonempty guarded row. The ordinary-color refutation applies again. Consequently $z$ must be retained. A retained $z$ need share no live symbol with any other extension. The same propagation has no premise across that gap.

## Checks and scope

[The checker](../experiments/check_the_opposite_loss_of_a_common_live_hall_answer.py) recomputes the local inventory, all overlaps and both source signs. [HallOrdinaryAntipode.lean](../lean/HallOrdinaryAntipode.lean) verifies the height step, overlap, unique exception away from $z$ and exhaustion by a switched pair. Lean 4.19 at trust zero reports no axioms for the first three declarations and propext, Classical.choice and Quot.sound for the last. The finite counts, inherited tests and prior refutation are separate premises.

The induced comparison leaves 33 versus 34 runs open, both at six shared NOT gates. It is a restriction on a named output. There is no transfer here to unrestricted polynomial computation. Further cases are paused pending an all-choice argument or a transfer changing a separate decision.
