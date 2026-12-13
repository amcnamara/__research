# The antipode of six switched Hall answers

**Suppose all six chosen live answers use the switch, and the terminal opposite all six is retained and labeled switched. Then a disabled high at a guard must have a paid extension and only ordinary enabled labels. Some ordinary terminal must specify at least two live symbols.** This applies also when the opposite label comes from the earlier unpaid input.

The distinction matters on real permissions. Omitting one guard family admits 58 switched labels and two ordinary terminals, each specifying just one live symbol. The obstruction with all families rules out that support for every choice of intermediate levels and every admissible payment pattern.

## Two types of label

Grant the [mixed-payment opening](when-two-live-hall-names-force-the-switch.md#premises-and-notation) on six ordered side-three blocks and a final singleton. Use the fixed extraction from a twenty-clique on the two shores of size nineteen, including overfull replies. Negative answers are unrestricted.

Use $P=510$, $Q=509$ and $D=508$. In each position choose one live symbol, meaning the enabled input with that symbol and five doubles has height at least 26. Here all six chosen replies are the singleton $S$. Let $z$ be the binary string opposite all six choices, called the antipode. It is retained unless its first four symbols are $PPPP$.

For a paid terminal, $A$ is its actual enabled label. An unpaid one uses the enabled label at the earlier full-last input with five doubles. When $A=S$, let $B$ be the ordinary disabled label at the same input that supplied $A$. Use its ordinary guard color. A purely virtual name absent from the binary inventory may use any class in its own block, since a charged equality would have to realize that name at the test and hence at a binary terminal. As in the [virtual comparison](the-missing-meets-of-two-guarded-hall-layers.md#which-layer-supplies-a-name), on a disabled high row all marked terminals, meaning those with $A=S$, agree on $B$. If the row has **any** paid extension their common color avoids its forbidden guard, even when the only marks are virtual.

A disabled high row has height at least 26. Restore its optional guard to the source symbol, 506 and 502 to $P$ or 381 to $Q$. Any refinement of that parent by additional single punctures above the disabled row which specifies a chosen live symbol has constant $A$ on its retained extensions. Indeed, [disagreement](when-two-live-hall-names-force-the-switch.md#an-ordinary-live-answer-and-its-possible-loss) caps its enabled height at 26 and forces the live answer $S$. Disabling would then leave at most 25.

In particular if a disabled high has both marked and unmarked extensions, **every prescribed symbol must be opposite the chosen live symbol**. Thus it contains $z$ whenever $z$ is retained.

## Filling the ordinary terminals

Suppose $z$ is retained and marked. Construct a single ordinary coloring using $B$ on marked terminals and the color $B(z)$ on every other terminal. This is a proof device, with no requirement that the new color be the actual output.

On each disabled high with a mark the coloring is constant. In a mixed row the marked $z$ supplies the common color. A row with marks only already had agreement. With any payment, the color survives the guard. A wholly unmarked high has constant color as well. The only possible failure is a wholly unmarked row with a paid extension at a guard losing $B(z)$.

Each of the 200 tests requires at least two disabled highs. The [checked mixed-payment refutation](a-sixth-shared-inversion-on-six-free-hall-blocks.md#finite-contradiction) excludes a single ordinary coloring satisfying their equalities and guard exclusions. The failure just identified must therefore occur. That row must prescribe a live symbol, or it would contain $z$. It has at least two distinct retained extensions. They differ in some other position, so one of them specifies a second live symbol.

If $z$ is missing, the geometry check below finds that the active extensions of every nonempty row are connected through shared live symbols. There cannot be a mixed disabled high. Use any one ordinary color for every unmarked terminal. Now for **each** color there must be a wholly unmarked high with a paid extension at its losing guard. The geometry check again gives a terminal specifying two live symbols. The case of a retained unmarked $z$ does not follow by these substitutions.

## The split at a missing corner

Connect two retained extensions of a row when they share any live symbol. At a disabled high the same enabled label is then forced along each component by refining at this position. The antipode is isolated when present. The [census](../experiments/check_the_antipode_of_six_switched_hall_positions.py) tests every orientation, all twenty basic and 180 guarded tests and all eight assignments.

| Row | One active component only | One plus antipode | Two plus antipode | Empty |
|---|---:|---:|---:|---:|
| Basic | 9,040 | 1,200 | 0 | 0 |
| Guarded | 86,328 | 5,152 | 168 | 512 |

The 168 exceptions leave two positions in the first four free, each with live symbol $P$. Their simultaneous live extension is missing at $PPPP$. The other three extensions need not have the same enabled label.

## A control with one family omitted

Choose live symbols $PPQQPP$ and omit just the ten tests guarding position six at 502. Take all retained prefixes paid, with the [sixth-block lift of 57](two-orders-of-a-switch-before-the-six-block-hall-projection.md#an-explicit-comparison-on-the-original-bits) in each layer at 28. Set $x=PQPPQQ$, $y=QPPPQQ$ and $z=QQPPQQ$. At $x$ use first-block 46 and at $y$ first-block 54, both at 27 in both layers. The remaining 58 endpoints use $S$ at 27 and sixth-block 46 at 26 on disabling.

On the guarded row with masks $(D,D,P,P,Q,381)$ the retained extensions are precisely $x,y,z$. Both layers read sixth-block 46 at 26 there, even though all three enabled labels differ and the three ordinary endpoint answers after disabling also differ.

The checker constructs every intermediate word for the 190 remaining tests and all partial prefixes of the retained endpoints. On 4,640 original inputs it checks 148,143 ordered comparisons, including 83,359 changes and 1,356 voluntary ones. Every test has at least six highs in each layer. The missing 502 guard loses the sixth-block 46. The substitution proof excludes the entire stated support when that family is restored, allowing all the disabled colors to change.

[HallSwitchedAntipode.lean](../lean/HallSwitchedAntipode.lean) verifies the replacement and the forced failure from the high-row and refutation premises. Lean 4.19 at trust zero reports propext, Classical.choice and Quot.sound. The finite geometry and the earlier checked refutation remain separate. The example is an induced comparison. The ordered full host still costs 33 or 34 runs and six shared NOTs. Neither this argument nor the example transfers a lower bound to unrestricted decision.
