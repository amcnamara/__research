# How many spare labels must move to answer a signed query?

December 15, 2026. Family 947.

**Result.** On the pinned cyclic signed trials, a deterministic polynomial procedure prepares a minimum list of legal words before it sees any query. For any single binary affine form on the printed names it then returns the attainable answers and an actual word for each. In the worst case the minimum list length is

```math
\begin{array}{ll}
\Theta(s^2+ts) & \text{for primary names alone},\\[0pt]
\Theta(s^4+ts^3) & \text{for all signed names}.
\end{array}
```

Here $s$ is the number of required spare labels and $t$ is the number of special labels per bank. With all real assignments in hand, it suffices to move three spare labels about each assignment's reference ordering for the primary queries. Five suffice for the whole printed word, including product names and private parity prefixes. Each bound is sharp. An empty trial returns the empty list.

The [earlier degree transfer](the-price-of-a-vacant-slot-on-both-signed-pins.md) makes even one neutral exclusion hard to derive in ordinary binary polynomial calculus. On the same compact files the [conditional size transfer](how-affine-cells-price-the-signed-neutral-slot-proofs.md) charges affine products assuming a preprint theorem. The algorithm here needs neither that premise nor the counting proof. It certifies coverage by a structural argument about the promised inputs. An individual list of checked words without this argument would certify only attainability.

## What was already available

I compared parity matching, affine hull extraction, low degree on permutation matrices, quadratic assignment, reachable spaces of weighted automata and interpolation by Hamming weight. [El Maalouly, Steiner and Wulf, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol283-isaac2023/LIPIcs.ISAAC.2023.28/LIPIcs.ISAAC.2023.28.pdf#page=14) gives deterministic matching with a prescribed parity on edges. The [joint residual controls](joint-residual-controls.md) already extract a hull from one-bit queries. A general charge on a rectangle entry may fail to split into a charge on each of two chosen endpoints. The XOR around a rectangle would have to vanish, and a charge on one corner violates that condition. Products across different slots pose another obstruction to this direct pricing.

For a **fixed** set of real entries, there is also a generic polynomial algorithm. The [forward-space construction in Kiefer, Proposition 2.1](https://arxiv.org/pdf/2009.01217#page=3) keeps actual words producing a basis. Take permutation generators acting on the monomials up to degree two in the spare placement matrix. This permutes the monomial coordinates, and the reachable span from one permutation gives all needed evaluations. I grant this approach. Below I obtain a sharp radius around a fixed permutation, acquire every needed real assignment from the public data, and compute tight word counts for the original signed sites.

## Obtaining all partial assignments from the clauses

Use the pinned cyclic family in the [two-bank reader](choosing-the-same-slots-for-two-sets-of-odd-demands.md#a-variable-number-of-spare-demands) with $`s,t\ge3`$, $`m=2t+s-1`$ slots, optional extra even left label $`E\in\{0,1\}`$ and optionally a neutral spare of even demand. Keep that reader's parser and faithful menu hypotheses. Use the completed print with all primary bits present, no free XOR wires and an invertible primary chart. The [constructor](../experiments/spanning_the_signed_slot_words_by_moving_five_spares.py) receives only signed triples. It does not recognize the cyclic promise.

Grant the public recovery up to translations and a linear change on the column span. Each local entry is a different point, each selected tuple fixes the primary bits, and all AND, pad and private XOR values are determined. In particular, the pin fixes the sole additional primary parameter. No pair of local entries of a pinned slot has the same contribution. Hence the public routine keeping a single point for each distinct contribution loses no words here.

Apply the [active-count formula](what-survives-a-change-of-drawing-on-the-public-spare-menus.md#counting-the-cyclic-controls-from-their-public-data). At pin zero even the minimum real weight exceeds $`k=2t-1`$. At one it equals $k$, the budget after reserving $s$ slots. Thus all complete solutions have exactly $k$ real choices and use each required spare once. There are $`t2^{3-E}`$ partial tuples with blanks instead of spare names. The first $t$ slots are active. Exactly one of the next $t$ is blank and every one of the last $`s-1`$ is blank. Each of the $t$ possible omissions occurs. The active count calculation gives $`2^{3-E}`$ tuples per omission. These statements use the original layout for analysis only.

Normalize all spare sets, paying their translations on the target. Recover the odd spare list, including the translated zero entry if required, and a graphic image of the active target. Retain that single graphic representation throughout. In particular no assumption about equal displayed odd counts on the two shores is needed. Visit slots in public order. Try each real option or **one** blank. A real choice toggles its two endpoints in the residual demand and costs a unit of budget. A blank changes neither. On the suffix ask the existing matching algorithm for the minimum number of active slots satisfying the residual parity. Empty suffixes are handled by the residual itself.

Reject if the budget is negative, exceeds the length of the suffix, or is below the minimum, treating infeasibility as infinity. A smaller suffix minimum would combine with the prefix to contradict the root minimum. Thus each surviving prefix really extends at its exact budget. Its blanks and subsequent idle positions can be filled from the common pool in any order. The number of matching calls is at most one plus five times $m$ times the number of final partial tuples. With growing $t$ the procedure still has polynomial cost, including the initial call on a dead trial. This argument depends on tightness and the small number of **partial** tuples.

## A sharp radius on permutations

Measure the distance from a reference placement by the number of positions where it differs, taking the reference as the identity. Let $d$ be positive. Every binary polynomial of degree at most $d$ on permutation matrices is determined by its values within radius $`2d+1`$. More precisely, each evaluation outside the ball is a binary sum of evaluations inside it, with the same coefficients for all such polynomials.

Take a permutation moving at least $`2d+2`$ positions. Pair consecutive positions within each nontrivial cycle, leaving one unused position in each odd cycle. Pair these leftovers across different cycles, discarding at most one. Select $`d+1`$ of the resulting disjoint pairs. Exchange the images at any subset of them. A monomial accesses at most $d$ rows and ignores at least one exchange, so its XOR over the cube is zero. The same holds for each polynomial. Any nonempty subset using a within-cycle pair fixes at least one new position and loses no old fixed position. A subset using only cross-cycle pairs merges disjoint pairs of cycles and leaves the support unchanged. Induct on the number moved, breaking ties by the number of nontrivial cycles. This expresses the initial evaluation using the other cube vertices and then the ball. [Lean](../lean/MovingFewSparePositions.lean) checks the cancellation for commuting maps and arbitrary sums whose individual terms each ignore one map. The construction of the pairs and the induction on permutations are mathematical arguments.

For sharpness when $`s\ge2d+1`$, take the first $`2d`$ indices of $`P+P^{\mathsf T}`$ and sum, over their pairings, the products of the corresponding entries. This is the Pfaffian of degree $d$ in characteristic two. If a fixed point is among these indices its row vanishes. If at most $`2d`$ positions move and all these indices move, they form a union of cycles. A transposition gives zero rows, an odd cycle has no pairing along its edges, and an even cycle of length at least four has two. Thus the result is zero. A cycle on the initial $`2d+1`$ positions leaves a path on the selected indices with one perfect matching, giving one.

## Applying the radius and minimizing the list

Fix a partial tuple. The chosen points depend affinely on the spare permutation matrix $P$, since each slot selects a single local vertex. The primary lift is affine. A signed AND has degree at most two, and each private XOR is an affine combination of primaries, constants and these products. Use radius three or five accordingly. In particular $`O(ts^5)`$ actual words suffice before compression in the full case. The program evaluates the signed gates on the batch, verifies every clause, and compares the first and last answers with independent expansion. The private parity chains contribute no extra rank beyond constant, primary and product columns.

Augment each word by a leading one. Retain original rows forming a binary basis. The rank is exactly the minimum list length. An omitted answer corresponds to a form constant on the list and different somewhere else, which is impossible with the same span. Conversely, a strict subspace admits a separating functional. The constant coordinate handles an affine offset and the empty list. Binary elimination on a matrix of width at most one plus the printed name count and with polynomially many rows suffices. At query time simply evaluate the form on this basis and return the stored original rows for its attained values. Nothing requires forming a new candidate by XOR of legal words.

For the asymptotic upper bounds, use the private layout only to count functions. There are $`O(s^2)`$ ordinary spare indicators on the final $`s-1`$ slots. The remaining choices can be described by the $`O(t)`$ indicators of the partial tuple and their refinements by the spare name at the unique blank in the second bank. These refinements form a partition with $`O(ts)`$ cells. They determine all choices in the first two banks, so products between them are already linear in the partition. This gives dimension at most $`O(s^2+ts)`$ for the primaries and $`O(s^4+ts^3)`$ for all products. The data-dependent permutation references need not agree.

For lower bounds, choose disjoint sets of ordinary idle positions $A,B$ and disjoint sets of spare names $C,D$, all of size proportional to $s$ for large $s$. Restrict to assignments with one fixed partial tuple. The indicators of a placement in $`A\times C`$ and another in $`B\times D`$ span $`\Omega(s^4)`$ dimensions. Indeed for any specified pair, realize just those two entries of the two marked rectangles and no others. This is possible by making each set at most a quarter of the available positions, filling the remaining marked positions with names outside both marked sets, then filling the other positions arbitrarily. Single entries similarly give $`\Omega(s^2)`$.

For the second contribution use the omitted slot of the second bank, its chosen spare from $C$, and one placement in $`B\times D`$. Each omission is possible. The same filling argument isolates one conjunction among these $`\Omega(ts^3)`$ functions, while the omitted position and its name alone give $`\Omega(ts)`$. Taking the maximum of the lower bounds suffices up to constants. Bounded $s$ needs only the omission terms. These tests are affine in the primary names for single positions, since a vertex indicator is affine on a simplex. For pairs of positions the tests are quadratic.

### Making every quadratic test a signed affine reading

Here is an explicit chart, implemented in the [literal test](../experiments/reading_the_signed_slot_lifts_at_the_first_missing_radius.py). Include the pin in the $p$ primaries. In suffix coordinates the guard polars are consecutive pairs along paths. Pick $`b=\lceil\log_3 p\rceil`$ disjoint such pairs, reserving the last pair in each of seven slots. There is room since the smallest width is six, the slot count is at least eight, and for slot width $w$ the available $`m\lfloor(w-2)/2\rfloor`$ is at least $`2mw/7`$, exceeding $b$ for $`mw\ge48`$.

Use these $`2b`$ rows in the change from physical bits to suffixes. For each physical input column use a distinct string of length $b$ of nonzero two-bit symbols. Include the string entirely of $11$ and each change of one symbol to $01$ or $10$. The column differences include every unit direction, so the rows are independent. Complete with unit rows. Two distinct columns have different nonzero symbols on some pair, with determinant one. Hence the coefficient on every pair is nonzero in some polar, so some row in every basis used for the print must include that product. The sum of the seven reserved guards supplies rank fourteen for lengthening short rows, as in the [compact writer](how-affine-cells-price-the-signed-neutral-slot-proofs.md#a-short-print-with-dense-inverse). The signed gate outputs together with affine corrections now furnish every quadratic test. This establishes the worst-case size lower bound and realizes the Pfaffian obstruction at a fixed partial tuple. These all-product charts need no assumption from the earlier size proof.

## Signed comparisons

The following are ranks including the constant column. The zero pins have no words. Each positive file was checked on both signs, with all 24 partial assignments and every spare permutation for ground truth. Each radius uses the sorted public ordering of the odd spares on the ordered blank positions of each partial tuple.

| Clauses | Legal words | Named bits queried | Radius zero | Two | Three | Four | Five | All |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 363,785 | 576 | Primary | 9 | 21 | 24 | 24 | 24 | 24 |
| 363,785 | 576 | All | 24 | 96 | 136 | 156 | 156 | 156 |
| 14,595 | 17,280 | Primary | 9 | 38 | 44 | 44 | 44 | 44 |
| 14,595 | 17,280 | All | 12 | 51 | 85 | 86 | 86 | 86 |
| 84,684 | 2,880 | Primary | 9 | 30 | 33 | 33 | 33 | 33 |
| 84,684 | 2,880 | All | 24 | 147 | 228 | 317 | 319 | 319 |

On the compact chart one fixed partial tuple spans only 26 primary and 50 total directions including the constant. Varying real choices matters. At radius three the compact trial still misses a full-word query. On the all-product chart 91 primaries give all 4,095 pairs. The procedure `pivots` finds a parity on 143 old names that vanishes on the first 2,208 checked words and becomes one on the next, at radius five. On a fixed partial tuple the full ranks rise from 71 to 78 between radii four and five. The table's last two rows give the obstruction even with **every** partial tuple granted, for the reference orderings tested. This is a worst-case radius about fixed references. The test does not optimize a different reference for every tuple.

The [comparison script](../experiments/reading_the_signed_slot_lifts_at_the_first_missing_radius.py) also checks translated menus separately through $`t=9`$ and $`s=10`$, both optional-label settings. There it finds 72 or 36 partial tuples on the positive side and none on the other. Use the [graphic executable](which-graphic-menu-differences-allow-an-actual-choice.md#reproduction-and-scope) via `CMR_GRAPHIC` with Python and NetworkX. These checks cover the declared instances. The growing bound uses the preceding rank and radius arguments.

## Another cost on the three-shore comparison

The [signed three-shore trials](which-colour-survives-the-cubic-equations-on-a-signed-choice.md) have a different lift. Grant acquisition of actual rare covers, and keep the cyclic majority wiring of the [printed source](rainbow-matchings-on-the-two-pure-shores-of-the-compact-sat-source.md). In positive exterior signs let $`x_j`$ denote a rare choice and $`y_j,z_j`$ the two other sites. Each cover uses exactly one triple per color. The pair rows forbid selecting two in a color, and the first shore demands at least as many selections as colors.

If triple $i$ is selected in a color, the other two bits there vanish and $`y_{i+1}=1`$ in the local cyclic order. Write $`a=z_{i+1}`$, $`b=y_{i-1}`$ and $`c=z_{i-1}`$. The remaining conditions are $`a\lor c`$ and $`b\lor c`$. There are five possibilities, including $111$ and each single flip from it. Hence each rare cover has exactly $`5^q`$ lifts for $q$ colors. Its canonical lift has $`y_j=z_j=1+x_j`$ everywhere. That lift is affine in the rare bits. Within this fiber $`z_j`$ can vary precisely when $`x_j=0`$, and $`y_j`$ precisely when $`x_{j+1}=1`$.

Take any actual basis of the augmented rare incidence rows. The condition for varying a given site is itself affine, so if possible at all it occurs on some basis row. Add one lifted word with that single site flipped for each such site. Projection to the rare coordinates proves independence of the canonical part and the added differences are independent units. Conversely every lift differs from its canonical row only in these coordinates. This proves the exact minimum size for a one-answer list, conditional only on already having the rare basis. The [checker](../experiments/one_change_per_free_site_of_the_signed_triple_lift.py) locates flips by literal rescoring and uses a separate exhaustive search for these small rare sets.

| Trial | Rare pin | Covers | Augmented rare rank | Sites with a flip | Minimum full list |
| --- | --- | ---: | ---: | ---: | ---: |
| 16, seed 134 | Open or index 42 | 1 | 1 | 48 | 49 |
| 16, seed 134 | Index 7 | 0 | 0 | 0 | 0 |
| 42, twist 8602 | Open | 35 | 25 | 250 | 275 |
| 42, twist 8602 | Index 0 | 13 | 12 | 239 | 251 |
| 42, twist 8602 | Index 1 | 0 | 0 | 0 | 0 |
| 42, twist 8602 | Index 2 | 22 | 19 | 243 | 262 |

Both renamings at seeds 37 and 38 give the same counts. For example the 35-cover source needs 275 actual words for one arbitrary affine query on all names. The 35 canonical lifts alone miss many possible answers. This tests the cost after the covers are obtained. It gives no general polynomial solver for three-dimensional matching.

All statements here concern a single bit at a time. Even within one three-shore color both $a$ and $c$ individually attain zero while their simultaneous zero is impossible. The affine hull cannot serve as a list of legal completions for a tuple of prescribed answers.
