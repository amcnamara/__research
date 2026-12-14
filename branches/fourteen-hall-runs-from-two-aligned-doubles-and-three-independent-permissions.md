# Fourteen Hall runs from two aligned doubles, then one per added permission through three

**Result.** Take two ordered four-by-four blocks, each with the two zero permissions of the hexadecimal mask `ff77` permanently absent. Allow every other diagonal permission independently. Append $t$ ordered one-by-one blocks with one free permission each. For $`0\le t\le3`$ the exact worst positive run count of a named Hall selector is $14+t$. The inversion optimum is four for $t=0,1,2$ and **five at $`t=3`$**, even with arbitrary outputs on negative graphs. A circuit attaining each optimum returns zero on negatives.

The [ordered host](hall-witness-switches-on-ordered-triangular-block-hosts.md) fills all cells below the block diagonal and none above it. Each shore is a clique of size $8+t$. A valid report selects $9+t$ vertices forming a clique. Use the established extraction to a tag and local word, which cannot increase runs even for overfull reports. A local word is a five-set of vertices at a four-block or an enabled singleton permission at a one-block. Independence of the tag from the rest of the input is never assumed. The reverse map adds all earlier columns and later rows.

## The first finite comparison

For a positive input, let $L$ be the largest number of constant runs of the extracted report on a descending positive chain starting there. If $v$ is below $u$, then $`L(v)\le L(u)`$, strictly if the reports differ. For a local mask $x$, let $p(x)$ be its deletion game price. It is zero on negative masks. Otherwise minimize, over legal five-sets, one plus the largest successor price upon deleting a required edge. At every point
```math
L \ge B := p(x)+p(y)+|z|,
```
where $z$ is the set of enabled independent permissions. This is the additive game bound, valid also when one block has no legal local reply. Call a point **cheap** at equality and **bounded** at $`L\le B+1`$.

Write $D$ for `ff77`. It has price six. The [three-stage certificate](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md) proves that a point with a $D$ coordinate is never cheap at any fixed companion input. That argument also applies to any tag game with extra independent permissions. The two copies of the certificate alone leave slack. A [partial assignment](../experiments/check_two_peak_rows_and_three_columns_below_the_hall_doubles.py) on their $18^2$ pairs has cap 13, the applicable aligned floors and at least one noncheap entry for each stage against each fixed companion. It passes 4,860 strict comparisons and has six positions between opposite-tag reports above and below. It makes no claim about masks outside these lists.

## Three price-four peaks

Use row-major cells numbered from zero and eight-bit labels with rows first. For each mask take the intersection of the menus of **all** its submasks at the same price, including itself. The finite check computes these intersections by enumeration.

| Mask | Price | Common five-set | Mask after enabling `0800` |
| --- | ---: | ---: | --- |
| `3777` | 4 | 55 | `3f77` |
| `5777` | 4 | 87 | `5f77` |
| `6777` | 4 | 103 | `6f77` |
| `ff77` | 6 | 124 | already enabled |

Call the first three masks peaks. Each pairwise intersection of distinct peaks still has price four. None of the three masks in the last column for these peaks supports 124. The second peak supplies a third direction in addition to the two already used by the earlier terminal certificate.

**At most one cheap peak.** Fix the other input and the independent permissions, collectively of price $K$. If two different peaks were cheap, each would have level $4+K$ and the comparison at their intersection would force a common report. It would be unchanged on every same-price submask of either peak. The two local menu intersections are disjoint. Thus the report must be in the companion. Delete one of its required edges so the companion price drops by at most one. The level falls at both peaks, forcing price exactly $K-1$ and two cheap peaks again. The terminal case $K=0$ cannot supply a companion report. This proves the claim.

There is a related restriction on two bounded points at the same local mask $x$ against distinct opposite peaks. Suppose both reports select from $x$ and both require an edge absent at some price-preserving restriction of $x$. Restrict to that same submask at both inputs. Both reports change, giving two cheap opposite peaks. This is impossible. In particular a common local word at the two bounded points must survive all price-preserving restrictions of $x$.

## Two peak rows against three peak columns

Select two peaks in one block and all three in the other, with $k$ independent singleton permissions. **For $`0\le k\le4`$, at least one of the six corners with all permissions enabled has $`L\ge10+k`$.** The game here allows the full lower cones of the selected peaks and all subsets of the $k$ singletons. The following argument and finite certificates prove this statement by induction on $k$.

Suppose all six corners are bounded. Call a corner high if its excess $L-B$ is one. Intersect the two row peaks. At least two columns are noncheap at that intersection, so the two row entries in each of those columns are high with a common report within the column. Intersect these two columns. At least one row is noncheap at their intersection, so all four corners agree. Intersect the remaining column with either one. The same reasoning includes a fifth high corner with this report.

The report on the four-corner rectangle cannot come from the row block. In each row it would have to survive every price-preserving restriction by the preceding two-point test. The two rows have disjoint common menus. The column case is identical. This already rules out $k=0$. For $`k>0`$ the report is a singleton. Delete that singleton. Every bounded corner reporting it stays bounded on the smaller instance, since its level falls and the price falls by one. Every cheap corner also stays bounded. By induction the sixth corner must therefore be high and have a different report. Permuting the independent slots puts the common singleton first. Permuting the first three local columns in each block permutes its three peaks arbitrarily, so we can make the exceptional corner last. The selected two rows form an unordered pair and can be swapped. Only the restricted game needs these symmetries.

[HallFivePeakEntries.lean](../lean/HallFivePeakEntries.lean) checks the five-corner agreement from the vertical agreements and horizontal meet hypothesis. Its second lemma checks equality of the common words on row pairs sharing a row. Lean 4.19.0 at trust zero reports propext for `five` and propext, Classical.choice and Quot.sound for `glue`. The game arguments supplying the hypotheses and the following finite refutations are separate.

### Refuting the normalized cases

[The checker](../experiments/check_two_peak_rows_and_three_columns_below_the_hall_doubles.py) takes the two rows with their meet, the three columns with their three meets, and each subset of the $k$ independent slots. All these local masks have price four. Each input stores a tag, eight membership bits, and the predicates $`L\le B`$ and $`L\le B+1`$. Membership bits may be fixed to zero on singleton tags in a true extracted selector. In the test they can be arbitrary there. A block tag requires at least five selected vertices with no denied cross edge.

A cheap local report must survive every restriction preserving its local price. The two bounded points test uses every edge absent at some such restriction. The checker enforces the at-most-one-cheap rule for each pair of distinct peaks at each opposite mask. When an inclusion preserves $B$, both threshold predicates pass down. If the upper point is cheap, or if it is bounded and the lower point is noncheap, equal levels force equal reports. When one singleton is deleted, a cheap upper point forces a bounded lower point. Equality of reports is necessary if the upper point is cheap and the lower noncheap, or the upper is bounded and the lower unbounded. In each case the chain inequality leaves no other level. Larger excesses need no representation.

On every proper subset of singletons at least one corner must be unbounded by the induction hypothesis. Indeed, all descending chains there use only the retained permissions. On the full set all six are assumed bounded, with the five-entry normalization when $`k>0`$. Every such instance is unsatisfiable. Run `python3 -Bu experiments/check_two_peak_rows_and_three_columns_below_the_hall_doubles.py` with CaDiCaL 2.1.2 bundled with Lean 4.19.0. Each proof is regenerated in a temporary directory and independently [checked by positive unit-propagation hints](../experiments/check_three_inversions_for_optional_joint_certificates.py).

| $k$ | Variables | Clauses | Checked additions | Hints |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 216 | 4,200 | 274 | 2,676 |
| 1 | 468 | 9,542 | 286 | 2,066 |
| 2 | 1,008 | 21,712 | 3,209 | 15,300 |
| 3 | 2,160 | 49,412 | 8,038 | 81,594 |
| 4 | 4,608 | 112,252 | 37,718 | 681,310 |

## Return to the actual aligned doubles

**Correction to 589f0051.** Enabling 0800 does not supply a singleton over the entire cone. The graph 0800 is negative, and adding that permission to 3377 leaves its price unchanged. Use only the [verified grid lift](every-independent-permission-after-two-rooted-hall-blocks.md#price-the-internal-permission-on-the-actual-masks) with levels on the actual masks. Each peak and each pairwise meet has price four without that bit, five with it. The lifted menu gains precisely 244, a word requiring that bit. Use its own block tag together with this word as a switch name. At each peak the common same-price words are the original favorite and, if enabled, 244.

In particular the one-cheap rule holds for these actual masks. If two cheap peaks agree on 244 in their own block, deleting 0800 leaves them both cheap with it disabled. Otherwise the common word must come from the arbitrary companion. Apply the price descent there, even if the companion leaves the grid. This gives induction on companion price plus the first bit. As before, losing two bounded local reports by one price-preserving restriction would leave two cheap opposite peaks. Use these two-point constraints only for edges removable at equal price **in both settings**. The removable masks are 3044, 5022 and 6011 for the three peaks respectively, and zero at each meet. These losses suffice to force the original favorites on nonswitch local reports. They are invariant as a family under permutations of the first three columns. The reduced test treats all switch labels symmetrically, so relabeling the switch coordinates in the finite tables still works, regardless of whether the underlying host admits that symmetry.

The checker reruns all five cases with those weaker constraints. The first calculation above still applies to genuinely independent singleton blocks. Only the reduced calculation below is needed for the internal bits.

| $k$ | Variables | Clauses | Checked additions | Hints |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 216 | 4,191 | 189 | 2,321 |
| 1 | 468 | 9,524 | 280 | 1,692 |
| 2 | 1,008 | 21,676 | 3,139 | 15,862 |
| 3 | 2,160 | 49,340 | 8,114 | 89,507 |
| 4 | 4,608 | 112,108 | 35,727 | 628,460 |

**Three by three with up to five switches, including internal bits.** Through four, restrict to two rows. At five, suppose all nine corners are bounded. The agreement argument on each pair of rows gives one common singleton on at least five of those six entries. Any two pairs share a row, where at least two of the three columns carry each common report. Hence their reports agree. At most one of the nine corners misses this same singleton, as two exceptions would belong to some pair of rows. Delete the common singleton. Two complete rows stay bounded on four singletons, contradicting the verified case. This step avoids extrapolating the two-row computation to five.

**One double against three peaks with $`k\le4`$ switches, including the peak bit when present.** Suppose all three $(D,y)$ are bounded when the $k$ switches are enabled. Since the double always earns the extra unit, they have identical level $11+k$ and agree through their intersections. They cannot choose an ordinary peak favorite since the same comparison holds on every price-preserving descendant. A switch choice, including 244 in the lifted case, would leave this same hypothesis at $k-1$, which we exclude by induction starting at zero. A common report from $D$ must be 124 by the two-point test.

Restrict the double to any peak $x$ with permission `0800` additionally enabled. The word 124 fails, so every new level is at most $10+k$. The three-by-three grid with $k+1$ switches has every corner at most $10+k$, exactly its bounded threshold by the six actual prices. This contradicts the preceding calculation.

**Two doubles and $`t\le3`$ singleton permissions.** Suppose the top level were at most $13+t$. A singleton report contradicts the result at $t-1$ by deleting it, with none available at zero. If either double is chosen, it must use 124, since the other double guarantees the extra unit on all same-price descendants. Restrict the chosen double to each peak with `0800` enabled and count its 244 as a switch on the grid as above. Every level is at most $12+t$. This produces the forbidden bounded instance of one double against three peaks with $t+1$ switches including the internal bit. The lower bound is therefore $14+t$. This restores the $t=0,1$ premises used by [the nineteen-run proof](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md).

## Upper and original signed words

Reflect the columns before and after using the [side-four table](checking-positive-only-side-four-hall-witnesses-on-the-whole-permission-lattice.md). At `ff77` the unreflected table has rank eight. The reflected table has rank seven since the reflected mask is `ffee`. Use these two seven-run selectors in order, then the first available singleton. This upper bound matches $14+t$.

The [emitted circuit](../experiments/check_the_seventeenth_hall_run_on_eleven_per_shore.py) uses the earlier positive rank thresholds and shared inversion decoder. Sum all local unary thresholds and the singleton bits by positive sorting. On positive graphs the first sorted threshold is one. Decode totals $`1,\ldots,14+t`$, then reverse the comparator tape to obtain the threshold complements. At total zero an independent positive live bit suppresses all outputs. This saves the otherwise unnecessary seventeenth level at $t=2$. Restoring opposite membership bits on positives uses a second positive sort of the fixed-weight output and no more NOTs. The matching lower on NOTs follows since a fixed inversion signature permits only one equal-weight word on its chain interval.

| Side | Free inputs | Entries | With opposite bits | NOTs | Tested inputs | Runs attained |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 28 | 7,293 | 7,853 | 4 | 33,038 | 14 |
| 9 | 29 | 7,393 | 8,113 | 4 | 33,040 | 15 |
| 10 | 30 | 7,498 | 8,398 | 4 | 33,043 | 16 |
| 11 | 31 | 7,611 | 8,711 | 5 | 33,048 | 17 |

At side eleven add two isolates for a 24-vertex half-clique print. The last two twelve-sets on the chain are `1ffe00` and `3ffc00`. Each completed 2,784,348-bit physical word passes all 7,146,576 clauses on its own input. Deleting cross-edge $(9,20)$ invalidates the earlier word at exactly the one-based clause 7,145,824. This checks the named outputs on an existing original verifier. The inversion count covers vertex membership. The physical completion is scored separately. Ordinary polynomial matching remains available. The argument does not establish a separation for arbitrary circuits or justify adding one run for an arbitrary singleton on other starting hosts.
