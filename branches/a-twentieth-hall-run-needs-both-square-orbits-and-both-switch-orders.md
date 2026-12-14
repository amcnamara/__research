# A twentieth Hall run needs both square orbits and both switch orders in the finite test

**On two free side-four blocks and two independent single permissions, the optimum is 20 positive runs.** Both required orders of deleting the singletons matter in the certificate. Keeping just one order leaves a feasible table. So does keeping both orders and either one of the two kinds of square holes. These are controls on a necessary test, with no extension claimed for either table. The actual optimum for naming the clique stays at **five shared NOTs**.

The two shores are cliques of size ten. The cross matrix is block lower triangular of sizes 4, 4, 1, 1 with all cells present strictly below those blocks and absent strictly above. The 34 diagonal cells are arbitrary independent bits. A positive output is any eleven-clique, represented by its twenty membership bits. Negative outputs are unrestricted for the lower bound. Extract the first block used on the row side, necessarily the last used on the column side, and retain the requisite five or two local names in a fixed public order. This [extraction and extension](forcing-the-same-nine-name-hall-reply-on-an-overfull-rectangle.md) allows surplus names before extraction and any returns to abandoned blocks.

Let $L$ be the maximum number of constant runs starting at an input over descending chains of positive inputs. A restriction cannot increase $L$ and must decrease it strictly on every report change, including a voluntary one. Use $F$ for the full large block, $P$ for a single puncture, $D$ for an aligned double, $T$ for a collinear triple, and $S$ for four holes in a square. Their deletion prices are respectively 8, 7, 6, 6 and 6. These use [one plus the worst remaining price after deleting a required cell, minimized over words](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md#setup-and-inherited-bounds). Prices always add to a lower bound. A single available switch contributes one.

## Two compulsory changes above the tested inputs

Suppose the top is capped at 19. Extend the [one-switch argument](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md#what-the-two-top-reports-must-do) as follows. Write $k$ for the number of enabled switches. On the two large blocks a type $F,D,T$ on either side gives at least one extra unit above the price sum. Use the [repaired double bound](a-fixed-row-before-the-hall-switch.md) $14+k$ on two doubles and the [mixed bound](a-triangle-against-a-square-before-the-hall-switch.md#the-mixed-bound) $14+k$ on a double and a triple. The latter uses a triangle against a four-cycle and does not assume two free side-three blocks cost twelve.

Two different doubles are linked when their intersection still has price six. Each double has a distinct favorite, its unique report common to every price-six restriction.

1. Against any fixed companion of price $K$, three collinear punctures cannot all attain $7+K$. Each would agree across all further aligned second holes through the double floor. In a report local to the puncture, this excludes both endpoints of its missing cell. A common such report across all three punctures would have only four available vertices. A common companion report allows a maximizing deletion there keeping all three cheap, down to the impossible price-zero case.
2. Against a collinear triple of punctures, two linked doubles cannot have all six levels at most $14+k$. Each would be at its floor. The levels on double-double intersections along each triple also have floor $14+k$, forcing a common report within each triple. A puncture-side report again lacks five vertices. Different reports between the two triples would make three punctures cheap at their common double intersection. A common double-side report would have to be both favorites, since losing it on a price-six restriction makes three punctures cheap. A switch report gives the same six caps at $k-1$ on its deletion. This proves the exclusion for every subset of the two switches.
3. Two linked doubles opposite $F$ cannot both have level at most $15+k$. Each price-six restriction retains that floor because of $F$. A common report cannot be both favorites. A switch again reduces the same assertion to one fewer switch, and a report on $F$ uses three collinear cells whose punctures give the six forbidden caps.

At the top, a switch report would give a cap of 18 on the remaining one-switch product, contrary to its known cost 19. Put the top report in block A and let $W$ be its required rectangle. The $`(P_e,F)`$ inputs with $e$ in $W$ have level exactly 18. Across each collinear triple the reports coincide. Otherwise two distinct unequal pairs would give linked doubles at level at most 17, forbidden by step 3. A common A report gives the same contradiction by the [local triple test](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md#when-both-blocks-have-holes). Overlapping triples agree. If $W$ has six cells, disagreeing parallel triples give three linked perpendicular doubles, again impossible.

**This common report cannot be a switch.** Disable just that switch and keep the other one available. On the lower product some puncture from $W$ must still reach 18. Indeed if all were capped at 17, use the original top A word whenever $W$ is intact and the lower selector otherwise. The former segment costs one run. The latter starts below one of those punctures. This constructs an 18-run selector on the full one-switch product, impossible. At the surviving puncture the upper level is also 18, so its report survives disabling the switch. Apply this independently to either switch, allowing the surviving puncture to differ.

[HallPuncturesAfterOneDisabledSwitch.lean](../lean/HallPuncturesAfterOneDisabledSwitch.lean) formalizes this last step as `expensive` and `survives`. Its hypotheses include the lower product's optimum, validity and the puncture cover of the region where the proposed prefix word is illegal. The earlier [two-word splice](../lean/HallNineNameReports.lean) used two fixed words and cap 17. Here the actual lower selector need not start with the proposed word. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` reports propext, Classical.choice and Quot.sound for each declaration.

Consequently the common report belongs to block B. Let $V$ be its required rectangle. Every positive point lacking a cell of $W$ and one of $V$ has level at most **17** at every switch setting. This applies with arbitrary choices depending on both switches and all the other permissions.

## Common restriction and the two square orbits

Each rectangle contains three collinear cells. Independently transpose and relabel the two extracted large blocks so each such triple is in rows 0, 1, 2 of column 0. Keep masks missing at least one designated cell. The graph of comparisons and its lower bounds are in these new coordinates. No symmetry of the actual selector is assumed.

The [original face](eighteen-hall-runs-when-either-block-can-be-revisited.md#reduction-to-one-common-face) has 3 punctures, 15 doubles and 13 triples per axis, then 18 squares. Every square uses column 0 and one other column. Its two rows meet the designated three in either one row or two rows, giving nine squares of each kind. Retain all pairs except square against square. There are $49^2-18^2=2077$ points per setting of the two switches. Descending continuations count toward $L$ even outside this finite test.

The [checker](../experiments/check_both_orders_for_the_twentieth_hall_run.py) enforces the following necessary conditions.

* The floor adds $k$ to 14 for puncture-puncture, puncture-double, puncture-triple, double-double and double-triple pairs, or to 13 for the other retained pairs. Only the nine single-single pairs with both switches available may be raised unconditionally to 17, since these are maximal.
* At a puncture against a square, equality with the floor forces a puncture-side word to avoid both endpoints of the hole. Forbid simultaneous equality over the three punctures. Include also the six-point exclusions of step 2 in both orientations.
* In the setting with both switches off, some puncture pair costs at least 16. At either one-switch setting some puncture pair costs at least 17. These follow from the [earlier residual refutations](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md#the-two-residual-slices), since otherwise all descendants of the nine tops obey the excluded cap. These consequences are kept even on the smaller controls, for the settings they contain.
* Threshold variables mean $`L\le j`$. For a retained comparison from upper $u$ to lower $v$ require $`L(u)\le j`$ to imply $`L(v)\le j`$. If additionally $`L(v)>j-1`$, an equality flag enforces agreement of all twelve report bits. Include the immediate comparisons of both retained mask axes and either individual switch deletion.
* Exactly one of four tags is selected. A singleton must be available and uses constant padding of eight ones. Large-block labels have at least five set bits, exactly five at the nine maximal points of the refutation. The two endpoints of any missing cell cannot both occur in its own block. Taking exactly five everywhere is allowed.

If any of the nine top reports belongs to a large block, send that point to the first one and that tag to A. The stabilizer permuting the other two designated rows and three nondesignated columns gives 13 possible representatives among 36 legal choices there. If all nine choose a singleton, classify the nine-bit pattern under row and column permutations of this three-by-three array, transposition and complement. These act on whole coordinates or switch names. There are 13 orbits. Exclude the constant case since removing the common switch caps an entire one-switch slice at 16. Retain all twelve others, with no further pin at the first point.

## Proof and controls

Run `python3 -Bu experiments/check_both_orders_for_the_twentieth_hall_run.py` with CaDiCaL 2.1.2 from Lean 4.19.0, or supply the executable in `CADICAL`. Each formula has 159,728 variables. The [positive-hint checker](../experiments/check_three_inversions_for_optional_joint_certificates.py) verifies unit propagation for each derived clause through the empty clause. The two refutations rule out the 17 cap.

| Case | Clauses | Checked additions | Positive hints |
|---|---:|---:|---:|
| Local report at some top | 1,968,313 | 365,127 | 22,935,761 |
| Singleton reports at every top | 1,968,741 | 167,086 | 5,928,775 |

The solver only supplies candidate tables in the controls. All clauses and all comparable pairs including equality were checked directly, trimming large-block words in the same order. Setting 3 means both permissions, 1 and 2 the individual permissions, and 0 neither.

| Retained square types | Settings in order | Points | Comparisons | Maximum levels in order |
|---|---|---:|---:|---|
| One designated row | 3, 1, 2, 0 | 6,076 | 147,537 | 17, 17, 17, 16 |
| Two designated rows | 3, 1, 2, 0 | 6,076 | 178,965 | 17, 17, 17, 16 |
| Both | 3, 1, 0 | 6,231 | 161,214 | 17, 17, 17 |

Exchanging switch names gives the other deletion order. This comparison allows new answers at every point, including the former [exceptional A252 corner](a-triangle-against-a-square-before-the-hall-switch.md#why-the-free-side-four-proof-still-needs-square-constraints). Neither incomplete set of comparisons establishes a selector for the original problem. The proof uses both square orbits collectively, with no claim that every individual square is necessary.

## Named output

The [two nine-run blocks](checking-positive-only-side-four-hall-witnesses-on-the-whole-permission-lattice.md) followed by the two singletons attain 20. The shared sorted thresholds require five NOTs and return zero on every negative. Four NOTs allow at most 16 monotone intervals on a chain, each constant on these equal-weight reports. The actual circuit has 47,640 entries before opposite rails and 48,540 with them. It passed 131,351 checks, including both isolated tables in full and a 20-run chain. At the last change both large blocks are empty. Hexadecimal names 7ff00 and ffe00 at switch masks 3 and 2 respectively extend to 2,330,613 named bits apiece with zero losses on 5,981,976 clauses. The old word fails only clause 5,981,328 after deleting $(8,18)$.

This proves a search cost for this host. No unrestricted circuit lower bound follows. A third switch would require additional comparisons or a uniform argument.
