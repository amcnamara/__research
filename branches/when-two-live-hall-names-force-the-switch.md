# When two live Hall names force the switch

**If a retained terminal specifies two live symbols whose answers differ, its enabled label must be the switch.** This holds for every choice of one live symbol per coordinate under the mixed-payment opening. An ordinary label can therefore meet live symbols in at most one class of identical answers.

There is a second restriction. If an ordinary live answer can be lost at a compatible puncture, then all but at most one of the enabled labels on that slice agree. These results allow the earlier unpaid prefixes and arbitrary intermediate names.

## Premises and notation

Use the [ordered host and height convention](one-hall-coordinate-before-the-guard.md#what-the-one-coordinate-comparison-requires). Name a twenty-clique on the positives of six side-three permission blocks and a final singleton. The floor on an enabled terminal or partial profile is 25. Use a deterministic extraction of the decisive block and four local names, or the switch $S$, also on overfull replies. A change of extracted answer forces a strict drop in height. Negative replies are unrestricted.

Grant the [mixed-payment opening](one-sided-hall-switches-and-the-eighteen-guard-families.md#the-constraint-on-a-more-general-opening). In each of six positions the terminal symbols are $P=510,Q=509$, with common restriction $D=508$. Retain all sixty strings except those beginning with $PPPP$. The first five positions determine payment. For each pair of the first five positions, some setting has all its retained extensions paid. At a paid terminal use its actual enabled extracted answer as label $A$. At an unpaid one use the virtual enabled answer at the earlier common input with five doubles and last block full.

We use these inherited conclusions.

1. At height at least 27 enabled, all retained extensions agree on $A$. If there is a paid extension, this is the actual answer at the input. This holds on arbitrary partial profiles with the other positions at $D$ and also after a guard loss. It follows by the [earlier-intersection comparison](a-sixth-shared-inversion-on-six-free-hall-blocks.md#a-common-name-at-the-earlier-intersection) shifted up one level.
2. A test varies three single punctures and fixes all others at $D$, optionally replacing one fixed mask with 506 or 502 under $P$, or 381 under $Q$. Each test has at least two rows reaching 27 enabled. Moreover for **each position and each symbol** some guarded high row there has a paid switched extension. For the latter use [switch substitution](one-sided-hall-switches-and-the-eighteen-guard-families.md#the-constraint-on-a-more-general-opening) at a guard with that symbol. All retained extensions of that row have label $S$.

For position $i$ choose either symbol $`b_i`$ at which the input with all other masks $D$ has enabled height at least 26. Such a live symbol exists by the aligned-pair bound. Let $`C_i`$ be the extracted answer on that input. Cost 26 is not assumed.

## An ordinary live answer and its possible loss

Suppose $`C_i`$ is ordinary and a price-four guard at position $j$ under symbol $a$ loses it. Require $`a=b_i`$ when $i=j$. Fix $`b_i`$ and $a$, and consider all retained binary extensions.

For every remaining position $k$, at least one of the two halves fixing its symbol has constant $A$. Otherwise both partial profiles with these three prescriptions, using $D$ elsewhere, have height at most 26 by disagreement. Each lies above the chosen live input, so each has height 26 and gives $`C_i`$. Apply the same guard at $j$ to both. The two heights become 25 while the punctures at $k$ are still opposite with identical companions. This violates the aligned-pair bound.

Choose one constant half for each free position. There is a chosen half intersecting every other one. Indeed a pair can be disjoint only if four fixed symbols together force the omitted $PPPP$. This requires $i,j$ to be distinct in the first four positions, leaving position five free to connect them. Each chosen half is nonempty. Thus all the chosen values agree, and only the string avoiding every chosen half can differ. Across 198 compatible choices using the three listed guards, 3,360 half selections have all pair intersections and 96 need the connecting half.

If $i=j$, the common label is necessarily $S$. The paid switched row for that position and symbol has at least two retained extensions. A guarded row fixes four symbols and has zero, two, three or four retained extensions. In the [preceding finite table](one-hall-coordinate-before-the-guard.md#a-simultaneous-table-for-the-unguarded-comparison) position one at $P$ has exactly 27 switch labels and one ordinary label, with first-block 46 live and lost under 502. Thus the exception occurs on that partial comparison.

The switch case has a different consequence. If $`C_i=S`$ and a disabled row reaches 26, restore any guard to the source symbol. If this parent specifies $`b_i`$, all $A$ labels above it agree. Otherwise its enabled height is at most 26, hence exactly 26 with name $S$. The disabled row below it would have height at most 25. The same proof applies on any refinement of the parent still above the disabled row.

## Different live answers

For each pair $i,j$ with $`C_i`$ different from $`C_j`$, fix their two live symbols and leave the other four positions at $D$. This input must have enabled height at least 27, since at 26 it would have to give both distinct answers. Thus the binary extensions of this pair have one common label.

All these pair slices have the **same** label $W$. Pairs sharing a position have a common retained extension, since together they fix at most three symbols. Two disjoint pairs can be joined by a pair with differing answers using one position from each. Let $M$ be the union of these pair slices.

Suppose $W$ ordinary. For each position and symbol there must be a nonempty guarded row entirely outside $M$, by the paid switched witness above. In this test we waive the requirement of payment. Partition the positions by equality of the actual $`C_i`$. Of the 12,928 choices of signs and a nonconstant partition, only 640 meet the requirement. Of those, 624 have class sizes 3 and 3, and 16 have sizes 2 and 4.

Now take one guard losing $W$. The guards cover all ordinary extracted four-sets at a binary terminal. If $W$ appears only virtually and cannot occur at a paid terminal, any guard works. A high row touching $M$ must be wholly unpaid. Indeed a paid extension would force the actual excluded word. This argument does not require that the extension in $M$ itself be paid.

For each of the twelve possible position and source-symbol choices of this guard, use its ten tests. On each test, at least two rows must either avoid $M$ or be wholly unpaid. This condition only becomes easier when more prefixes are left unpaid. Test all [4,886 maximal unpaid sets](which-prefix-families-avoid-the-sixth-hall-loss.md), including the 134 smaller maximal ones. For each test keep a bit for every such set meeting the two-row condition. The intersection across tests is always empty.

| Sizes of the two classes | One test suffices | Two needed | Three needed |
|---|---:|---:|---:|
| 3 and 3 | 3,744 | 3,744 | 0 |
| 2 and 4 | 96 | 80 | 16 |

For example, take $PQQQPP$ and classes 1234 and 56. At guard source $Q$ in position five, every pair of tests permits some maximal unpaid set under this relaxation. Tests 123, 124 and 134 together permit none. This contradiction excludes every ordinary $W$.

## Verification and limit

Run the [Python verifier](../experiments/check_live_hall_names_on_the_sixty_terminal_profiles.py) with assertions enabled. It recomputes the maximal sets, the connected components of the pair slices and all 7,680 final guard comparisons. [HallLiveSlice.lean](../lean/HallLiveSlice.lean) checks the height implications and the one-exception argument with a connecting half. Lean 4.19 at trust zero reports no axioms for the four declarations. The finite counts, switched-witness theorem and projection premises are separate.

The argument grants the mixed opening. In particular it has no mixed pair to use if all six live answers coincide. It does not yet give one ordinary labeling that survives all disabled tests. The exact range on the whole host remains 33 to 34 runs at six shared inversions. This is a bound on the named output.
