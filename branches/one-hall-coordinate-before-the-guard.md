# One Hall coordinate before the guard

**The common orientation on unguarded triples is feasible. A fourth puncture between a test and the terminal inputs can nevertheless invalidate the entire choice of terminal replies.** The obstruction here needs two tests and only 23 of the sixty endpoints. It allows a fresh choice of every high assignment, live symbol and intermediate reply.

Use the [two layers](the-missing-meets-of-two-guarded-hall-layers.md) of six ordered side-three permission blocks and a final singleton. A positive answer is a twenty-clique on the two shores of size nineteen. Use the same fixed extraction to a block and four local names, or to the singleton $S$, even on overfull reports. The height $L$ counts runs on descending positive chains starting at the input. Changing the extraction costs a drop, including a voluntary change. Negative replies are unrestricted.

## What the one-coordinate comparison requires

Write $P=510$, $Q=509$, $D=508$ and $F=511$. A profile using the first three masks only has floor 25 with the switch enabled and 24 disabled. The same holds with a guard 506, 502 or 381 in one position. The first two guards lie under $P$ and the third under $Q$. Each of twenty triples of positions varies over $P,Q$, leaving the rest at $D$. The 180 further tests replace one fixed $D$ by a guard. Each test needs at least two enabled assignments at 27 or higher and at least two disabled assignments at 26 or higher, by the [seven-corner bound](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates).

Call a symbol **live** at position $i$ if the input with that symbol at $i$ and all other positions at $D$ is strictly above its floor. At least one symbol is live by the [aligned-pair bound](overlapping-cubes-force-the-seventeenth-run-on-three-free-hall-blocks.md#the-positive-permission-problem). The choices in the two layers may differ.

Suppose an unguarded profile extends a live enabled symbol, and two of its enabled ancestors disagree at heights at most 27. The profile has height at most 26 by disagreement and at least 26 by liveness. Thus it gives the live reply. This includes every forced tie from the [earlier comparison](the-missing-meets-of-two-guarded-hall-layers.md#earlier-disagreement-plus-a-disabled-high).

Now let $t$ be a **guarded** assignment and $p$ its unguarded parent obtained by restoring the guard to its source symbol. At the guarded coordinate the one-symbol input can be incomparable with $t$. But it is still below $p$. If two enabled ancestors of $p$ disagree under the cap of 27 and $t$ is a disabled high, then

```math
26 \le L(t^-) \le L(p^+) \le 26 .
```

In particular, any switched ancestor of height at most 27 specifies its disabled answer at $t^-$, at $p^+$, and at any live enabled one-symbol input below $p^+$. A live answer inherited this way can in turn be lost on a different guard.

## A simultaneous table for the unguarded comparison

Use the original unpaid prefix $PPPQP$ and the [same earlier words](the-missing-meets-of-two-guarded-hall-layers.md#actual-simultaneous-control). Keep the sixty binary strings outside the four beginning with $PPPP$, in lexicographic order with $P$ first. Use A, B, C for first-block 46, first-block 54, sixth-block 46 in both layers at 27. D, E, F give the same respective disabled names at 26 and give $S$ when enabled at 27.

```
FFFFFFFFFFFFDDDFFFDFFFAFFFDFAABDAFDFAFAFAFDFAADDFFDFFFAFFFDF
```

Choose the live symbols $PQPQQQ$ in both layers. In the [construction](../experiments/check_one_hall_coordinate_before_dropping_a_guard.py), a profile costing just one above the floor and specifying any live symbol answers with first-block 46 on the unguarded restrictions. This rule also holds for the disabled layer. The construction lowers some disabled levels from 26 to 25 to make that possible.

All ten unguarded triples where the enabled rule fixes first-block 46 at 26 with position one equal to $P$ admit the further loss to 502. Their other two symbols agree with the corresponding positions of $QQPQP$ on the remaining axes. Include those losses and all six of their restrictions with at most one single puncture left. Use first-block 54 at the floor there in both layers.

The 3,978 entries include the earlier inputs, terminals, both layers on all 200 tests, every unguarded restriction with at most two single punctures and the sixteen added restrictions per layer. All 94,839 comparable pairs pass, including 69,508 changes of which 11,892 are voluntary. Every test has two non-antipodal highs in each layer. These are levels on this finite comparison only.

## Two tests that prevent any extension of the endpoints

Retain just the following letters at their original indices, all paid. Here A can be any ordinary answer, F switches to sixth-block 46, and D switches to any different disabled answer. Only the enabled upper cap of 27 is needed. D and F thus give disabled heights at most 26.

```
--F--F-F----D--F--DF--AF--DFA--D-F--A-----D-A---F-D---AF-FD-
```

Let $R$ denote sixth-block 46. Consider the live enabled choice at position two.

| Live symbol | Varying positions | Extra guard | Assignments blocked by D and F | Assignments forcing $R$ if high | Other |
|---|---|---|---:|---:|---:|
| $P$ | 235 | none | 5 | 2 | 1 |
| $Q$ | 134 | 381 at position two | 5 | 2 | 1 |

The rows concern disabled highs. In the first row the two forcing assignments on 235 are $PPP,PQP$. In the second row those on 134 are $PQP,QQP$. In each case the remaining exceptional assignment cannot supply both highs. D and F together preclude a disabled high by conflicting answers. Each forcing assignment has A and F above its unguarded parent, which bounds that enabled parent by 26. In the first row this parent is the same profile with the switch on. In the second it has four single punctures, including $Q$ in place of 381. These two possible four-position inputs were missing from the table. In both rows the live answer must be $R$.

Write $a$ for the chosen symbol. At each of $236=(a,P,P)$ and $236=(a,Q,P)$ there is an A and a switched endpoint. Thus these enabled inputs read $R$ at 26. Restrict the sixth block from $P$ to 502. This loses $R$ while preserving price four. The resulting inputs have opposite punctures at position three with identical companions, both at the floor of 25. This is impossible.

The 23-letter count is sharp for the displayed **coverage rule on this code**. In the 235 test the assignment $QQP$ has only F, so all four assignments with second position $P$ require two endpoints each. On the other half the guarded 134 test requires seven pairs. Its $QPP$ assignment has no F. The other three assignments with position three equal to $P$ have only D and F. Thus in these seven pairs there is no ordinary endpoint with position two equal to $Q$ and position three equal to $P$. The corresponding 236 conflict requires one more, giving $8+14+1=23$. No minimality is claimed across other tests or certificates.

## Verification and scope

Run the Python checker with assertions enabled. [HallBeforeGuard.lean](../lean/HallBeforeGuard.lean) checks the conflicting-parent cap, the guarded transfer to an incomparable live input, the two-high implication with one exception and the final aligned loss. Lean 4.19 at trust zero reports propext, Classical.choice and Quot.sound. The menu census and height premises are separate. This comparison rules out the specified endpoints and leaves arbitrary endpoints open. The total is still 33 or 34 runs, both at six shared inversions. It gives no unrestricted decision bound.
