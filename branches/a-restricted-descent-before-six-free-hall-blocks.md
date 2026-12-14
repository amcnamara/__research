# A restricted descent before six free Hall blocks

**Four free side-three blocks require 22 runs. Six require at least 32 and admit 33.** Thus four need five shared NOTs and the five-versus-six choice remains open for six. A table on 729 restrictions shows a specific limit of the triple tests.

In the [ordered model](a-common-switch-on-three-hall-blocks.md) each shore is a clique of side $3k$ and each diagonal three-by-three block is independent. Below the diagonal all cross permissions are on, above it all are off. A selector must name $3k+1$ vertices of a clique on positive inputs. On negative inputs the lower bound allows arbitrary outputs. The upper bound gives zero. As before extract a single tag and a local four-set in fixed order, retaining all allowed changes and returns. Use $L$ for the maximum number of runs of identical reports on a positive descending chain from a given input. Any change costs at least one level, including a change while the old report remains legal.

## Which settings must survive a deletion

Write $p$ for the dynamic price, zero on empty menus and otherwise the minimum over reports of one plus the maximum price after deleting a required permission. The sum of prices is a floor on $L$. A full three-by-three block costs five. A puncture costs four and has a unique favorite surviving every restriction of price four. Two aligned punctures have different favorites and meet at price four. Against a fixed setting of the remaining blocks they cannot both attain the floor. One full block forces at least one extra level. These assertions and the argument for [one covered cube](a-common-switch-on-three-hall-blocks.md#reading-one-companion-answer) are used here.

The earlier descent calls for losing a report $w$ at $x$ by moving to $`a\subseteq x`$ of price $p(x)-1$. For every earlier $`y\supseteq x`$ of price at most $p(x)+1$, one must also lose $w$ on some $`b\subseteq y`$ of price $p(y)-1$ with $`a\subseteq b`$. Requiring this at every $x$ fails on **30 choices of mask and exact four-set** on six masks. For instance, at decimal mask 504 and report 46 the two earlier settings 508 and 505 alone prevent it. All masks are row major from the least significant bit. The low three report bits are rows.

Fix the initial mask $g$ instead. Call a setting $`x\subseteq g`$ usable if for each legal exact report it has such a move $a$ with two requirements.

* The direct destination $a$ is usable.
* Test every earlier $y$ with $`x\subseteq y\subseteq g`$ and $`p(y)\le p(x)+1`$. Its own $b$ can be any submask satisfying the comparison above.

Empty menus are usable. Compute this in increasing mask order. A direct move lowers the price, so it is always a proper restriction. **Every one of the 512 initial masks is usable for its own test.** The [finite check](../experiments/check_the_price_gap_on_six_free_hall_blocks.py) finds 19,605 usable settings over the 512 separate tests. They involve 6,117 legal report instances and 21,192 earlier-setting comparisons. In particular 511 admits 488 settings, 510 admits 250, and 508 admits all 128. The last example allows a step from 508 with answer 39 to 504 because the conflicting 505 is unavailable at this root.

For a product use these tests separately in each factor. The selected factor loses its answer and all others keep their current values. In an earlier tuple that factor has gained at most one unit by monotonicity of all prices, so the local comparison applies. Leave the other earlier settings unchanged. This proves the product rule with arbitrary earlier witnesses, including earlier masks outside the usable family.

Apply this rule to three independent aligned pairs of punctures against fixed companion masks of side three. At each corner the floor is $12+p(x)$, writing $p(x)$ for the sum over companions. If every corner costs at most one more, the [single-cube argument](a-common-switch-on-three-hall-blocks.md#the-six-low-edges) forces one common companion name on the high edge intersections. The descending argument preserves coverage of all corners. A direct move always remains usable. Any auxiliary witness in the proof only has to remain in the original submask interval. This forces an impossible companion answer at price zero. Consequently **some corner costs at least $`14+p(x)`$**. This holds for every fixed tuple of companion masks.

Starting with three full blocks also gives at least $17+p(x)$. Follow the [three-loss argument](a-common-switch-on-three-hall-blocks.md#the-first-three-losses) under the contrary bound $16+p(x)$. During each of the three steps a common companion reply can be removed and the simultaneous bound retained. The cube argument just proved applies at whichever companion tuple is reached, using that tuple as the new root. With $`k\ge3`$ unrestricted full blocks the lower bound is therefore $5k+2$.

[HallCurrentAndEarlier.lean](../lean/HallCurrentAndEarlier.lean) checks this refinement of [DescendingHallCompanions.lean](../lean/DescendingHallCompanions.lean). Theorem `pair` checks the product, `descend` the retention of coverage, and `price` the resulting two-unit bound. The local tests and `GridLaws` geometry are separate premises. Build inside `lean/` using Lean 4.19.0 with `--trust=0 -DwarningAsError=true`. Compile the dependency with `-o temporary/DescendingHallCompanions.olean` and put that directory on `LEAN_PATH` for the second file. The first theorem reports propext and Quot.sound. The other two also report Classical.choice.

## An independent obstruction at four blocks

At a cap of 21, follow the first three losses with four full blocks. While a full block remains, one extra unit is mandatory. Hence the cap equals the lower bound on all aligned choices after each step, also on their price-preserving intersections and restrictions. The common report must use a fresh block, since no old coordinate has the same favorite for both holes. This forces a fourth loss.

All sixteen resulting corners have price sixteen and level at most seventeen. Each three-dimensional face, keeping a single puncture fixed in the fourth coordinate, is directly covered. Its high edges must share an outside name. Two such faces fixing different coordinates share a square with at least one high edge of each direction. That edge would need to name two different blocks on the same physical graph. The checker verifies disjoint canonical names for all 48 choices of square and direction. The contradiction rules out 21. Two [eleven-run panels](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md) attain 22.

## Where the six-block argument stops

At a cap of 32 on six full blocks the new lower bound forces only the first four fresh losses by this argument. After them two full blocks remain and the guaranteed extra unit alone leaves slack. To test the proposed last step, even **grant** two further fresh losses leading to six aligned pairs. Their corners would cost at most $32-6=26$ on a price floor of 24. Relabel each pair's holes as cells 0 and 1. Their intersection and two endpoints correspond to symbols 0, 1, 2 with masks 508, 510, 509 respectively. On the $3^6$ inputs write a level as 24 plus an increment.

Let $c$ be the first symbol. Among the other five symbols count $u$ ones and $v$ twos. Use only the first block and its two favorite names 54 and 46. The first applicable rule gives this table.

| Condition | Increment | Name |
|---|---:|---:|
| $`v\ge3`$ or $c=2$ and $`u+v>0`$ | 2 | 46 |
| $c=1$ and $`u\ge3`$ | 2 | 54 |
| $c=2$ | 1 | 46 |
| $`c+u+v>0`$ | 1 | 54 |
| Center | 0 | 54 |

Both names are legal at every symbol. Check their canonical nineteen-vertex lifts against the actual graph. All 15,625 comparable pairs pass, including 5,377 changes. The increment never increases under restriction, and each changed report costs one or more. At increments zero and one the first block's report persists through every price-preserving restriction of its mask.

Every one of the 540 choices of three varying coordinates with the remaining symbols fixed has a corner at increment two. When $c$ is a fixed single hole, there must even be one at increment two with its favorite. Otherwise a common price-preserving restriction of that first puncture removing the other name would put all eight corners within one of their floor. All 180 such checks pass. This verifies only these necessary conditions. In particular the table does not prescribe the continuation after deleting a further cell at price four, or imply a global 32-run selector.

## Real gates and original clauses

Run `python3 -Bu experiments/check_the_price_gap_on_six_free_hall_blocks.py`. The three-block reference gives costs 12, 12, 11 on its three empty faces. All 786,432 inputs passed the 36-rail checks. These face costs preclude granting an optimal eleven-run policy on every face.

Combine two or three pair panels by the shared threshold decoder. Test the positive word and its opposite rails on the computed chains and additional inputs. Every positive run in the displayed chains starts with a distinct NOT signature.

| Blocks | Positive input bits | Entries | Including opposite rails | NOTs | Tested inputs | Attained runs |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 36 | 114,473 | 115,793 | 5 | 549 | 22 |
| 6 | 54 | 172,811 | 175,871 | 6 | 1,296 | 33 |

At side twelve each completed 3,278,415-bit word passes all 8,414,696 original clauses. At the last change the old word fails only clause 8,413,288. At side eighteen both 7,089,789-bit words pass all 18,197,336 clauses and the old word fails only 18,194,896. The costs bound named outputs on these ordered hosts. The last two words use the six-NOT construction. There is no claim about unrestricted computation.
