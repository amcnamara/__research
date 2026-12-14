# How many Hall profiles transfer between two triples

**Two overlapping triples can still have no transferable assignment on the original triple. Adding its complement forces exactly one in the worst case.** The [six-block transfer](two-orders-of-a-switch-before-the-six-block-hall-projection.md#which-comparison-transfers) would need two. This is an exact result on prescribed terminal levels and a finite list of projection tests. The worst-chain gap for six free blocks and a singleton remains 33 versus 34 runs, both requiring six shared inversions.

## The precise comparison

Keep the positive permission inputs and the levels of the retained prefixes and terminals at [44a2343a](two-orders-of-a-switch-before-the-six-block-hall-projection.md#an-explicit-comparison-on-the-original-bits). On each shore there are six ordered blocks of three vertices followed by a singleton. The two shores are cliques, all strict lower blocks have full cross permission and the strict upper blocks are empty. Report twenty names forming a clique. Negative replies are unrestricted for lower bounds. The singleton permission can be enabled or disabled. Write $S$ for the unique reply using it as the decisive block. Every name change on restriction costs one, including voluntary changes.

In the first six blocks use masks $F=511$, $P=510$, $Q=509$, $D=508$. The last three have price four, with $D$ the intersection of the two punctures. Work with five-symbol prefixes from $P,Q$, excluding those starting $PPPP$. All thirty retained prefixes except $x=PPPQP$ are paid. The following are the two levels on the last mask, in enabled then disabled order.

| Prefix | Full | $P$ | $Q$ |
|---|---|---|---|
| Paid | 28, 28 | 27, 26 | 27, 27 |
| $x$ | 28, 27 | 27, 26 | 26, 26 |

Keep the earlier switch at the all-double prefix with the sixth block full at levels 27 and 26. Retained full-mask replies and the ten earlier pair witnesses also stay as before. In particular, both orders of disabling and puncturing a paid prefix have the displayed levels. The **names** at paid terminals may change.

For a triple such as 236, vary positions 2, 3 and 6 over $P,Q$ and fix the other three at $D$ unless otherwise specified. A high assignment reaches at least 27 enabled or 26 disabled. The [binary projection lemma](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates) requires two high assignments per layer. Call an assignment of 236 transferable in this comparison if every paid terminal above it can give the **same ordinary name** by choosing between its two layers. We even allow independent choices for different assignments. This is necessary for a pointwise transfer that uses the ordinary replies. We test agreement before any other requirements on the transferred word.

## Repairing the first overlap

At 234 with sixth $P$ the old disabled labels allowed just one high assignment. To be high a row needs all retained disabled terminal ancestors to agree at 26. For $PPP$ the first four $P$ exception removes both first-$`P`$ ancestors, leaving a common answer. For each of the other seven rows two retained ancestors use $U$ and two use $V$, the first-block lifts of local words 54 and 46. Thus at least two disabled terminal names must change to admit a second high.

Change the two disabled $P$ replies with prefixes $(P,P,Q,P,h)$ for $h=P,Q$ to $V$. Take level 26 and $V$ at the two disabled tests $(D,P,h,P,D,P)$. The [checker](../experiments/check_two_triples_linked_across_the_hall_switch.py) completes every shared comparison of 234 and 236 with all first and fifth masks held at $D$ and the remaining four allowed $P,Q,D$. It also carries the old retained terminals and partial earlier inputs. At 234 with sixth $P$ there are now two disabled highs and eight enabled highs. At 236 with fourth $D$ or $Q$, the enabled highs are disjoint from the disabled ones and **no assignment transfers**. The levels meet these particular tests. Other choices of triple can still fail.

## Why the complement forces one

Add 145 with the rest at $D$. Any enabled high of 236 ending in $Q$ uses an ordinary answer. Indeed it has a paid extension, at which the two layers tie at 27. Consider an enabled high of 236 ending in $P$ with answer $S$. Combine its first two symbols with any enabled high assignment of 145. If the resulting prefix is retained, the common enabled ancestor ending in $P$ has level 27, so both high assignments use $S$. But the 145 high also has the enabled ancestor ending in $Q$ at this prefix. That ancestor is too low or tied with its ordinary disabled reply, a contradiction.

Every such combination must therefore start with $PPPP$. Only $PPP$ can be an enabled switch high of 236, and then the two highs of 145 are forced to $PPP,PPQ$. Since 236 has at least two enabled highs, one is ordinary. Its paid enabled extensions must agree with that actual twenty-set. This reasoning does not limit the ordinary reports to a chosen alphabet or demand agreement across a strict drop.

[PairedHallProjections.lean](../lean/PairedHallProjections.lean) checks the complementary comparison and the implication from at most one exception to at least one common choice. Lean 4.19 with trust zero reports only propext, Classical.choice and Quot.sound on the three declarations. Mask membership and the projection bound remain separate premises.

## A tight table

The second comparison uses all twelve triples obtained by fixing one of positions 2, 3, 4, 6 to $P,Q,D$ and varying the remaining three, with positions 1 and 5 at $D$. Add 145 with the rest at $D$. All thirteen tests pass on **both** layers. The code generates the complete table in `second_label`. For example, use $V$ if the first and fourth prefix positions are both $P$, or if the third is $Q$, the fourth is $P$ and the second has either single symbol. At $P$ also use $V$ when the second and third are both $Q$. At $Q$ use $U$ when the fourth is $Q$ and at least one of the second and third is $Q$. The restrictions have explicit names as well.

The enabled highs of 236 are $PPP$ with $S$ and $QQP$ with $V$. Only $QQP$ transfers, and only with $V$. The 145 highs have exactly the forced settings above. A further projection, 156 with other positions at $D$, has **no possible enabled high** for this table. On each row there is an already cheaper ancestor or incompatible replies at level 27. The levels and names would need to change before this extra test could pass.

| Checked comparison | Input words | Ordered pairs including ties | Changed | Voluntary |
|---|---:|---:|---:|---:|
| First repair | 828 | 25,431 | 16,409 | 5,814 |
| With complementary test | 972 | 36,315 | 26,015 | 9,644 |

Run the Python checker with assertions enabled. Both comparisons verify every chosen twenty-set against the original permissions. No completion on the whole cube or unrestricted decision bound follows.
