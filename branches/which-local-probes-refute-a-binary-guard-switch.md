# Which local probes refute a binary guard switch?

December 13 UTC · Family 947 · [Signed reader](../experiments/refuting_a_prism_switch_with_two_residual_bits.py) · [Independent incidence and prefix check](../experiments/check_live_cells_at_the_binary_prism_branch.py) · [Lean cell proof](../lean/TwoProbesInsideAPrismGuard.lean)

On the [two-bank example](branching-on-a-recovered-binary-component-with-few-allowed-assignments.md) the combined price of the two children of any single split is too high, even after unit propagation and the specified correct guesses. There is a short way around that obstruction. For each trial switch value, try **two further bits** and run unit propagation at all four settings. A search over at most six endpoints per trial learns every required switch value on the original signed rows. One further bit anywhere fails to refute any of the wrong trials by this rule.

This checks the parsed primary CNF at `2b2a2cb7`, with the earlier [single-variable search](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md) and [joint branch](../experiments/branching_on_few_assignments_of_a_binary_prism_component.py) as comparators. Grant the original parser, q-Horn tests, single-cell calculation and [first replacement](reading-the-guarded-sat-marker-after-both-prism-splits.md). This review uses arbitrary signed name permutations. It makes no additional physical acquisition or thermal replay claim.

## A bounded refutation from the incidence list

Use the parent's $k$ switches per bank and extra switch $z$. A cell has groups $A,B,C$ with three bits each. Its row on $`A_i,B_j,C_l`$ forbids three equal bits of value $`[i+j+l\ne0\bmod 3]`$. An ordinary contact is a directed triangle of implications through a cell bit and two private bits, enabled at switch zero. Special contacts each expose three binary clauses at one switch value. In the unedited case they forbid $`X_0=X_1=h`$ for each group $X$, for a common $h$. For a bank switch this happens at one. For $z$ there is one such cell at each value, with one sign in the last cell changed on the positive instance.

The reader knows just the numbered signed rows. Try each polarity of every name on a short row. For that trial alone, take the triples shortened to binary rows by the chosen literal, counting unsigned endpoint degrees with multiplicity. Keep the endpoints of edges whose ends both have degree one. When there are at most six such names, try every two of them in all four settings. Reject the trial if propagation already conflicts or if some pair gives a contradiction on all four settings. Learn the opposite literals **simultaneously**, by tests on the unmodified clauses.

Every rejection is sound on any proper CNF of width at most three since the four assignments exhaust the choices. A queue processes the current units, satisfying a row or deleting a literal once per hit. For $s$ short-row names, this costs at most $`2s(1+4\cdot15)`$ linear propagation scans. A conflict among learned units certifies no solution. Otherwise pass the reduced formula to the earlier forest and supply the learned bits along with each set of caller pins, checking compatibility. A forest construction failure is a refusal. Vanished names remain available at their original indices.

For a fixed switch its ordinary contacts give disjoint triangles with degree two on each endpoint. Each special contact in the trial under test gives three isolated edges. This includes the sign edit. The ordinal of the switch and the identities of the groups are unnecessary. On any forbidden switch value the isolated pool contains $`A_0,B_0`$ in the contradictory cell. Every setting of that pair gives a unit conflict. For example when $h=0$ and both probes are zero, the pair clauses give $`A_1=B_1=1`$. The core gives $`C_0=1`$, so the row on $`A_1,B_1,C_0`$ fails.

The declaration `TwoProbesInsideAPrismGuard.twoProbes` proves all eight cases. It assumes a consistent partial assignment closed under each of the three directions of the ternary unit rule and both directions of the binary rule. It derives false from the two assigned probes. Closedness is required only for those thirty rows. Undoing a sign change on a variable exchanges its two assigned values and commutes with every rule. The rest of the input can add implications to this calculation.

Thus every bank switch is forced to zero and $z$ to one. On the negative instance both values of $z$ are rejected. On the positive instance the forced setting yields the parent's successful single-cell forests and preserves all their extensions. In particular the floor odds remain $`1:W`$, swapped if the observed parity is reversed, where

```math
 W_{\rm edited}=11\cdot 42^{3k+1}4^{3k},\qquad W_{\rm original}=0.
```

The factors count eleven edited-cell choices, 42 per other cell, and two free bits at each of the $3k$ ordinary contacts of $z$. As in the joint reader, deciding extensions of prefixes in the full primary order suffices for the two-name replacement draw.

## Why one more bit never suffices on the original trial

Begin with just one wrong trial and all its unit consequences. Binary exclusions can only force neighboring switches to zero. There are no assignments inside any cell. An additional unassigned switch at either value still leaves all interiors open, since no two true switches can violate an exclusion after this closure and exclusions propagate only zeros.

An additional interior assignment can spread around enabled implication triangles. Each such triangle duplicates a single anchor. The only further possible core assignment is the mate on a currently enabled special pair, in the **same** group. Every core triple needs two distinct groups to become unit. No new switch is forced. In a pending ordinary triangle the only pinned position can be its anchor or the original private guess, since its private bits have no other incidence. In a pending special contact at most one position has been assigned, as a cell has only one special contact. If the additional bit was already fixed, the agreeing value leaves the original closure unchanged. This proves the lower bound for one further split followed by ordinary unit propagation. Iterated tests of other implied literals, other inference systems and the parent's enumeration of feasible binary settings are outside this lower bound.

## Testing the earlier price on independent restrictions

Generate the cells in reverse order, then permute and flip names and shuffle rows and literals. Traverse components through row indices and sum $P(e)=e(2e-1)$ for each surviving piece, with $e$ its number of triples. At $k=2$ each sign gives 340 rows on 145 names. Directly enumerating all 32 binary settings leaves 14. Their cost is 160,272 against 225,456. Over all individual splits the cheapest price is 388,752, or 309,336 with units. Count each component's legal signed choices by recursive restriction. Independent pin compatibility is intersection with each local table above one common setting. The counts are zero and 10,387,180,198,821,888. The latter has only one live setting.

* The signed joint reader and the two-probe reader agree with the tables on 1,275 pin sets or prefixes, including 575 extendible ones. Every returned word passes every clause and pin. All 4,096 assignments of the disappeared names above one live word pass directly.
* On $`(x\lor y)`$ and $`(x\lor y\lor w)`$ three binary settings give the same empty residual. The direct branch trial keeps all three. The unrestricted bit $w$ doubles the count to six. This checks the trial separately from the earlier forest's shortcut.
* Over all wrong trials the two signed cases give 3,138 signs of additional unassigned names. None causes a unit conflict. The two-probe tests reject exactly five or six trials at $k=2$, seven or eight at $k=3$ and 21 or 22 at $k=10$.

For the growing exclusion, charge a private bit to the **cell**, including private bits controlled by an exposed switch. After $t$ correct guesses protect untouched cells among the first $3k$ and the unguessed noncross bank switches with untouched owner cells. Even full exposure of the other names cannot propagate into those cells, since they can vary independently. To keep a protected switch open, set it to one in a partial word, leave its entire owner cell open, and set all other names as in a true continuation. Its ordinary contacts relax, its exclusions are satisfied, and its opened cell has no units. This certificate also works for two protected switches in opposite banks with both owner cells open. Every propagated literal from the corresponding weaker pins must agree with the certificate, by induction. For a tested interior bit, keep a satisfying continuation through its chosen value and discard its cell and owner before applying the certificate elsewhere.

All retained switches still meet every retained cell. Each such cell contributes 27 core rows and three intact contact rows per retained switch to one component. Hence the two largest children, in suitable order, have at least

```math
 3(3k-1-t)(2k+6-t),\qquad 3(3k-1-t)(k+8-t)
```

triples. Grant the [integer comparison](../lean/ProtectedPrismBanks.lean) with $P(3(3k+2)(2k+10))$ for $`k\ge64`$ and $`20t\le k`$. This exclusion concerns the first protected split measured at its actual residual. It survives earlier restrictions to correct guesses and unit consequences. The two-probe rule explicitly tries inconsistent continuations in advance.

At $k=64$ one attack pins a cross endpoint, an opposite-bank private name and a core bit. A second touches three distinct owner cells through two private names and one core bit, including a free private name. Replay both with just the three pins and again with 1,065 and 1,331 exposures respectively. For each, split on both banks, one core bit, a private copy and a free private bit. All 40 child checks retain the bound. One switch at 1,331 exposures leaves 74,277 and 39,123 triples, against initial excess 80,316.

```sh
python3 -B experiments/check_live_cells_at_the_binary_prism_branch.py
lean --trust=0 -DwarningAsError=true lean/TwoProbesInsideAPrismGuard.lean
```

The Lean 4.19.0 check of the cell lemma reports no axioms. Discovery of the probes, the one-extra-bit lower bound, all growth claims and extension costs are mathematical arguments with executable controls. The test does not establish coverage for guards whose binary settings have many genuinely different external effects.
