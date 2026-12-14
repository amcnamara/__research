# Choosing the selectors before private guard pins

December 13 UTC · Family 947 · [Receiver](../experiments/choosing_the_selectors_before_private_prism_guard_pins.py) · [Cases](../experiments/private_release_cells_at_the_prism_marker.py) · [Extension checks](../experiments/check_selector_first_prism_guard_order.py) · [Lean](../lean/SelectorFirstPrism.lean)

**Separation.** On a polynomially recognized class of measured prism guards, one can list every marked primary word with polynomial delay and sample the original two-name law exactly in expected polynomial time. Deciding whether an arbitrary assignment to some **private** primaries has a marked extension is NP-complete on this class. Even the initial segment in one legal input numbering gives that hard decision. The sampler acquires a different order from the clauses.

## The ordering test

Use the [same measured input and signed inversion](eliminating-two-selector-boundaries-in-a-numbered-prism-guard.md#reuse-and-input). This includes the calibrated frame, comparisons with their outcomes, tap sign, unique default and unique labelled lift for every marked primary word. Keep earlier successes including the [common Horn orientation](recovering-one-horn-orientation-for-many-selector-prism-attachments.md), first on the whole guard and then on each independent component. Grant the previous attachment solver, implication test, ordinary pair projection and the first-replacement rule.

In one remaining component of literal volume $L$, try each group of names connected by the unit and binary clauses, and their union. Call the proposed selectors $S$. As before, require every row entirely on $S$ to be short and split all other rows by incidence on the remaining names. A piece $i$ has private interior $`B_i`$ and selector ends $`A_i`$. Require
```math
 2^{|A_i|}\le L
```
separately for each piece. Compile a [local extension forest](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md) for every full assignment of the ends, preserving all private names even if restricted rows disappear. Require every compilation to succeed. Each trial has polynomial cost.

Let $`T_i`$ be the end assignments admitting local extension **before any private pin**. An empty table certifies infeasibility. Otherwise take every pair of end positions, allowing a repeated position for a unit. Forbid each pair of values missing from the projection of $`T_i`$. Compare the resulting binary formula with $`T_i`$ on every end assignment. Require exact agreement. With no ends just test nonemptiness. The accepted system is the conjunction of these forbidden-pair clauses and the original short selector clauses. It recognizes exactly the selector words admitting simultaneous extensions, since the interiors are disjoint. A failed exactness test only rejects the trial.

Now put all newly selected names first. Within each of the two groups sort by recovered name, retaining every unused name in the second group. At each prefix:

* While fixing selectors, solve the binary system with the selector pins as units. Any returned setting has all its table entries present. Read an extension from each.
* Once the selectors are fixed, look up the one residual for each interior and test its actual private pins. Emptying a table entry here can prune the prefix. It cannot require trying a second selector setting.

The previously accepted components still answer arbitrary pins. Thus each visited prefix is feasible precisely when the test succeeds. A depth-first traversal prunes only empty subtrees, has polynomial delay even at exhaustion and returns words in the **original** name coordinates. Every primary word occurs exactly once. Distinct extensions at one table entry must remain distinct in this traversal. Using a single stored witness per selector word as the whole output list would change the law.

The [Lean replay](../lean/SelectorFirstPrism.lean) proves `projects`, `reads` and `anySolution` in namespace `SelectorFirstPrism` without axioms. In `anySolution` the supplied local queries are sound and complete, unpinned membership follows from the pair tests, and every piece with private pins has ends fixed among all solutions of the base selector constraints. Under these hypotheses **any** selector solution passing the unpinned projections suffices to decide extension. Transfer the pinned witnesses from a putative global word using equality on their own ends. All other pieces can use fresh witnesses. No closure hypothesis is needed on the pinned relations.

This also gives a direct comparison with out-of-order decisions. With private pins on pieces whose ends together contain $b$ unfixed selectors, try the $2^b$ settings there, with the same binary test and local calls. A bounded number of affected pieces costs polynomial time by the individual cap above. Even many affected pieces work when $b$ is logarithmic in $L$. The [early-pin test](../experiments/check_selector_first_prism_guard_order.py) uses an explicit cap. The public sampler always uses the chosen order.

## A single private release

In a [tripartite cell](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale) keep the 27 core rows on three groups $A,B,C$ of three private bits each. A triple of indices summing to zero modulo three gives an all-positive row, and every other triple gives an all-negative row. Add one fresh private bit $d$ and use signed literals $a,b,c$ on distinct selectors in the four further rows
```math
 (a,A_0,d),\quad(-d,-A_0,-A_1),\quad
 (b,B_0,B_1),\quad(c,C_0,C_1).
```
Minus denotes negation. All scopes are distinct triples within the cell and every private name has both signs. The 42 core words have a constant-zero group and a constant-one group. Counting those words gives the following multiplicities in lexicographic order of the three literal truths.

| Private release | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $d=0$ | 0 | 9 | 9 | 21 | 11 | 25 | 25 | 42 |
| $d=1$ | 11 | 18 | 18 | 25 | 11 | 18 | 18 | 25 |

At zero, three false selectors would forbid every group from being constant zero. Any true selector frees its group to take that role. At one, $A$ can always be zero. Thus the unpinned table is universal. Fixing just $d=0$ reveals the full ternary OR with all three pair projections still universal.

After fixing the ends, the forest compiler has one extra possible ternary $`(-d,-A_0,-A_1)`$ beyond the core. In a current connected piece, any remaining core triples form a product of three nonempty sides of sizes at most three. If there are $p$ such triples, choosing a bit on a side of minimum size $s$ removes at least $p/s$ from the ternary count on each branch. The extra row contributes at most one. For $s=1$ the two children have at most the extra row apiece. For $s=2$ use $`p\ge4`$, and for $s=3$ use $p=27$. In all cases, writing $j$ for the presence of the extra ternary, the strict release of budget follows from
```math
 2P(p-p/s+j)\lt P(p+j),\qquad P(t)=t(2t-1).
```
With only the extra row left, split any of its bits. With no ternary, all clauses are short. The argument continues after any successful split. Empty rows mean genuine failure for that branch, since all selectors of the local table have been fixed.

## A fixed connected bank for each input size

Use $2n$ selectors $`x_i`$ and three helpers for $`n\ge3`$. Join all selectors by short rows $`(z,x_i)`$ and a directed implication triangle through $z$ and the other two helpers. Assigning the three helpers one admits every selector word. Attach one independent release cell at each of the eight signings of each triple from the first $n$ selectors. Also use $n$ cells whose contacts are the three negative literals starting at positions $n+1$ through $2n$ of the cyclic list of $2n$ selectors. Thus
```math
 m=8\binom n3+n.
```
All primary names occur in both signs. There are no repeated scopes and all ternary contacts use three distinct names. The whole primary formula is connected. Order the private releases first, the selectors and helpers next and the core names last. The [guard compiler](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) preserves such a primary order in its numbered version. Further signed permutations are also allowed by the ordering test. Use the earlier rail ordering for either tap.

Given any proper 3-CNF over the first $n$ names, fix its clause releases to zero and all other releases to one. Repeated clauses can be merged. This is a single prefix of the displayed primary order. Its marked extensions correspond in existence exactly to satisfying assignments, by the preceding local table. A full primary word is a polynomial witness. The bank, its measurement program and the tap can be fixed from $n$ alone. Only the **query prefix** depends on the formula. These pins are a question about primary extensions on the recovered guard, not additional physical measurements. With no such pins the selector-first solver applies throughout, even at the same signed input. Under the external premise $P=BQP$, a uniform bounded-error quantum decision for all these prefixes would imply $P=NP$. Sampling this one pair does not supply such decisions.

For the older readers, each full core rules out a q-Horn chart. There is one short component. A helper set to one leaves all $31m$ ternary rows connected. At a selector split every core is still linked to at least two other selectors, all connected via $z$, and at most $m$ ternaries are lost. At a private split the other $m-1$ cells remain connected. These prices prevent the older two-sign drop. Every choice of the $2n$ selectors gives a different visible effect and the earlier per-effect and per-assignment budgets already have
```math
 2^{2n}mP(28)>P(31m).
```
Indeed each residual cell includes the 27 core rows and the connected extra ternary. The inequality holds at $n=3$ even against $2(31m)^2$, and $m$ grows by at most a factor four per increment of $n$. The earlier two-end test sees three ends. For a pair of opposite signs on the same triple the two cells have three incomparable signed contact tails each. In any selector orientation at least one of the cells has two helpful literals, so the static common renaming declines.

Unpinned adaptive learning with a local feasibility oracle could immediately accept the universal tables here. The point of the new order is to **avoid ever querying** the hard extension prefixes. A proof using true minimal semantic conflicts on already binary relations could also solve the selector stage. The next check compares the actual signed subsumption rule.

## A binary relation with a third contact

Use three selectors and the same short rows. Replace each release attachment by an ordinary core with contacts
```math
 (a,A_0,A_1),\quad(b,B_0,B_1),\quad(c,C_0,C_1),\quad(a,C_0,C_2).
```
Its unpinned projection is $`a\lor b`$. If both are false, all three groups must be nonzero. If one is true, use its group for zero and make the others constant one. Take the four literal triples
```math
 (1,2,3),\quad(-1,-2,3),\quad(-1,2,-3),\quad(1,-2,-3).
```
Their projections together forbid all four pairs on the first two selectors. Change the second literal of the first triple to negative, changing a **single** contact. This removes precisely one prohibition and permits $`x_1=x_2=0`$, either $`x_3`$, with helpers one. Directly enumerating the 42 choices in each cell and multiplying at each common selector setting gives 119,570 marked choices, against zero before the edit.

The previous common-orientation test declines on both signs. The [adaptive comparison](../experiments/check_selector_first_prism_guard_order.py) grants the earlier reset rule and the deletion solver with active subsumption. With both constant initial orientations it finds the positive word, but on the negative it declines after three or four resets. A conflict can retain the third literal even though that selector is irrelevant to the projected relation. The new test extracts the binary exclusions directly from the unpinned tables.

## Normalization and checks

For $W$ marked words with one unmarked default, use [first replacement and the positive-temperature race](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#the-returned-pair). Each successive marked word replaces the default with probability $1/(j+1)$ on visit $j$. Survival after $j$ visits is $1/(j+1)$ regardless of the order. Expected visits are at most $`1+\log(1+W)`$ with at most one additional exhaustion test. The off-floor arm takes a fresh test for floor zero. The recovered tap inversion assigns the sectors to the physical XOR and a fair bit completes the pair. This gives exact expected-polynomial sampling under the inherited temperature hypotheses. The deterministic-budget coin retains strict joint variation below $1/4$ under the checked short-coin bound.

* [All 278 relations](../experiments/check_selector_first_prism_guard_order.py) of arities zero through three give 188 exact binary descriptions, including empty tables. Every refused table has an explicit failed majority test. The earlier list already solves the unextended eight-cell case at $n=3$. We retain that success.
* On the extended bank at $n=3$, the [fixed shuffled program](../experiments/check_private_release_prefixes_in_scrambled_prism_names.py) has 56,277 labels. Of 256 private settings on the eight core releases, 255 lift to marked words and exactly one fails. The last three releases are left unpinned. Setting them all to one always suffices when the first eight permit a word. The old requirement of 186 pins exceeds 16. Another received control uses six selectors and seven cells, one positive triple and six cyclic negative triples. It has 36,225 labels and requires 119 against 16. The primary check at $n=4$ uses 36 cells and 371 names.
* With two cells on opposite triples the [complete enumeration](../experiments/check_every_word_after_reordering_prism_guard_pins.py) agrees in order with all 8,879 independently listed words on 26 primaries. Nine selector and helper settings permit 30 combined settings including the two releases. The first eight decisions have 89 feasible prefixes and 422 infeasible ones, counting all lengths including zero.
* The [six numbered checks](../experiments/numbered_prism_measurements_with_private_release_pins.py) start with **predecoded** canonical frames and shuffled two-name comparisons. Both tap signs on the two opposite triples give 10,782 service labels and 11,644,634 observations per run. Both signs on each binary example give 20,700 labels and 22,356,074 observations per run. Earlier pin demands are respectively 18 against 14 and 32 against 15. The earlier Horn and late split entries decline. The checked default and the first marked word when present pass the packed bundle verifier on 110,625,600 or 212,384,280 free names. The short-coin test used a calibrated upper bound on the activity. Repeated native templates are implicit and the exact thermal race was not simulated.

Lean 4.19.0 used mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The finite statements above separate the proof of order correctness from the forest, compiler and sampling arguments.

```sh
python3 -B experiments/private_release_cells_at_the_prism_marker.py
python3 -B experiments/check_selector_first_prism_guard_order.py
python3 -B experiments/check_every_word_after_reordering_prism_guard_pins.py
python3 -B experiments/check_private_release_prefixes_in_scrambled_prism_names.py
python3 -B experiments/numbered_prism_measurements_with_private_release_pins.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SelectorFirstPrism.lean
```
