# A majority after the last of five Hall squares

**The top two price levels and all their triple projections admit a 27-level table on five free blocks.** The same remains true when the first block alone can fall to any positive price. The extended policy's actual names force at least 28 runs on any completion, even if all assigned levels are forgotten. To save the run with this opening one must leave the first block while it is still live, within three targeted losses.

## What is being tested

Use the [ordered cross-permission input](hall-witness-switches-on-ordered-triangular-block-hosts.md) with five independent three-by-three blocks. Name a sixteen-clique on the two shores of size fifteen. The first row block and last column block coincide. A local four-set there lifts by adjoining the earlier columns and later rows. All local bit indices start at zero, with permission cells in row-major order. Negative outputs are unrestricted for the lower bounds and can be zero for the upper bounds.

The [three-block lower bound against arbitrary fixed companions](a-restricted-descent-before-six-free-hall-blocks.md#which-settings-must-survive-a-deletion) gives 27. Two [eleven-run pairs](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md) followed by one six-run single give 28. Thus five shared NOTs suffice and are necessary. Five independent singleton permissions put the range at 32 to 33. Indeed for the lower bound on the triple, add the singletons to the two side-three companions in the restricted descent. Losing a singleton sets that bit to zero at both the current and earlier settings, hence satisfies the [product premise](../lean/HallCurrentAndEarlier.lean). For the upper bound append the five cells by priority. This does not imply that an arbitrary sharper base lower bound adds to the singleton count.

For a positive input let $p$ be the sum of the dynamic block prices. The true height $L$ is the largest number of constant runs on a positive descending chain from that input. The proposed levels below are labels tested against necessary inequalities. They must dominate $p$, may never increase on restriction and must drop on a changed answer. On three varying aligned punctures against fixed other blocks, [seven of eight corners](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates) force some height at least $p+2$. Therefore every such triple must have at least two assignments reaching $p+2$.

## The comparison on the actual permissions

A full block costs five. Its nine single punctures and eighteen aligned double punctures cost four. Start with all five masks at these two prices. Then also allow any positive first mask, of which there are 265. The [verifier and explicit table](../experiments/check_majority_at_the_last_square_of_five_hall_blocks.py) use the following rule.

1. In order, take the first block allowing the square on cells 0, 1, 3 and 4. Its local answer is 27. Give it level $27-i$ for block index $`i=0,\ldots,4`$.
2. With no square left, blocks 2 through 4 in one-based order vote. A hole at 0 or 4 alone within the square votes zero. One at 1 or 3 alone votes one. An aligned pair within the square gives no vote. A choice is resolved when at least two votes agree. Losing permissions can erase votes but cannot flip them. Block 5 has no vote.
3. With first mask at price four, use its hole within 0 or 4 and that hole's favorite whenever neither 1 nor 3 is missing. Otherwise, on resolved vote 0 or 1, try the respective favorite 54 or 45 of holes 0 and 4. Give any of these successful choices level 22. Failing this, use the favorite of the missing hole at 1 or 3, respectively 46 or 53, at level 21.

For example restrict all blocks to holes 0 and 1. When the first hole is 0, take 54. When it is 1, take 54 or 45 by the vote. After removing either hole's other aligned cell, agreement keeps its name and disagreement can use 46. This works simultaneously at the four square edges. The [six-block proof](a-sixth-shared-inversion-on-six-free-hall-blocks.md) uses triples that can avoid one another. Every pair of triples of positions here meets.

There are 217 positive first masks of lower price with no square left. The checker stores three bytes per mask in increasing order, for votes zero, one and unresolved. The low six bits name the four-set. The bit of value 64 specifies level $p+2$ when on and $p+1$ otherwise. The 651-byte table came from a finite search over these choices, requiring all comparable inequalities, and at least one resolved vote with the larger label at each mask. A fresh check uses only the bytes, including all comparisons with the price-four positions.

### Why the projection tests pass

When no square is live, the last four masks each have price four. A triple that includes the first block varies it between a diagonal and an off-diagonal hole. The diagonal alone secures level 22. With the first block fixed, at least two of the varied blocks vote. There is always some resolved vote giving the higher level. For a price-four first mask at least one of 54 and 45 remains legal, as the local check verifies. For lower prices use the checked byte condition. Make both voting positions send the chosen bit. Either value of the third varying position now works. If an aligned pair also allows a live square, all four choices with that square live satisfy the bound. The same holds with an always live fixed square.

This argument also covers the [binary pair-projection criterion](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates). Such a family needs at least three varying positions since each symbol is required at least three times. If one varying position has a square available in one setting, that setting is realized. Otherwise use the first position when it varies, or the joint projection of two voting positions when it does not.

## Exact checks and their cost

Run `python3 -Bu experiments/check_majority_at_the_last_square_of_five_hall_blocks.py`. For comparisons, count each possible first-live-square transition by products of local multiplicities. When both inputs have lost all squares use the actual first-mask pair, three ordered vote transitions and the number of choices for the unused block. This computes the counts including equality without iterating the whole input order.

| Domain | Inputs | Ordered comparable pairs | Changed answers |
|---|---:|---:|---:|
| All five prices at least four | 17,210,368 | 6,240,321,451 | 2,535,085,976 |
| Any positive first mask, remaining prices at least four | 162,883,840 | 277,797,167,011 | 151,056,613,527 |

The verifier checks the actual sixteen-names on all 1,024 initial square-puncture combinations. It checks 163,840 varying triples with no square available and both companions at price four. Of these 15,360 have exactly two high assignments. With a fixed first block at lower price the check adds 888,832 triples. All pass. For an explicit double loss, with the other four blocks independently at punctures 510 and 509, half the votes give each of the following first-block chains.

| Vote | Masks | Local words | Levels |
|---|---|---|---|
| 0 | 509, 493, 485 | 54, 46, 39 | 22, 21, 20 |
| 1 | 509, 508, 500 | 45, 46, 39 | 22, 21, 20 |

Each next mask invalidates the previous word. A continuation cannot simply set a level based on the first mask alone at 485 or 500. One vote leaves a ceiling of 20 there by the change just displayed. Varying three remaining blocks at the same first mask requires at least two levels of 21.

## A compulsory departure with the same other four blocks

Keep the displayed **answers** while all prices are at least four. Suppose a full selector using them has at most 27 runs. With the first block empty, vary the other four masks between 510 and 509. By the binary projection bound, some tuple has height at least 18. Fix this one tuple for the whole argument.

From the full input take first puncture 509 and then the four prescribed punctures in order. Each disables the square currently reported. The vote at the resulting input determines which of 493 and 508 to take next in the first block. This loses 54 or 45 respectively while keeping price four. The selector must now report 46 there. Six changes have occurred. The remaining height is at most 21.

Whenever the first block still answers, erase one of its required cells leaving as much dynamic price as possible. The price falls by at most one by its recurrence, and the height falls by at least one. At every step the all-zero first mask with the fixed four-block tuple is a restriction. The height therefore stays at least 18. **Within at most three further deletions the first block must give way while its price is still positive.** Empty the other four blocks next and it has to return. This is a targeted version of the [earlier shift argument](../lean/TwoFurtherHallSwitches.lean).

The displayed extension to lower positive first prices fails that necessary test. It always answers in the first block until that block is empty. Six earlier changes and at least four more before the same tail of height 18 force at least 28 runs. This failure uses actual names and holds under any new choice of numerical levels.

[FiveHallVotes.lean](../lean/FiveHallVotes.lean) proves vote persistence and uniqueness without axioms, the two assignments with propext, and the bound on the number of first-block losses before departure with propext, Classical.choice and Quot.sound, at Lean 4.19.0 trust zero. The fixed tail and local mask comparisons are supplied separately.

A different policy may exchange the active tag at lower prices or use a different opening. The unresolved question is whether both vote-dependent branches can support these early departures on common restrictions. The 27-versus-28 range and the corresponding five-singleton decision remain open.
