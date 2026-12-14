# One Horn orientation for many selectors in a measured guard

December 13 UTC · Family 947 · [Reader](../experiments/a_common_horn_orientation_on_many_prism_selectors.py) · [Deletion test](../experiments/reusing_a_prism_guard_forest_after_deleting_rows.py) · [Lean](../lean/PrismHornSubsumption.lean)

**Result.** A reader can recover one order on each selector bit that works under **all** private pins, even when every attachment involves every selector. It tests this property using pairs of signed clauses. In the growing example a single attachment has a relation that cannot be expressed by binary constraints, and the combined relations have exponentially many different visible settings. The accepted reader gives exact extension, polynomial delay and exact expected-polynomial sampling of the two requested names.

## The received problem

Start with the [two-selector reader](eliminating-two-selector-boundaries-in-a-numbered-prism-guard.md) on the signed double-split guard. Require the same calibrated frame, unordered comparisons, tap and recovered unique default with either inversion. Preserve its successes first globally and then on individual connected components of the recovered signed primary clauses. For another component try as selectors $S$ the names of each connected piece of its short rows (length one or two) and their union. Require each row entirely on $S$ to be short. Partition the other rows by connected incidence after dropping $S$. Different parts have disjoint interiors. In a part write each original occurrence as
```math
 G_i(x)\ \lor\ R_i(y).
```
Here $`G_i`$ is the disjunction of selector literals in that row and $`R_i`$ is its remaining clause. At selector word $x$ call the occurrence active when $`G_i(x)`$ is false. There is no limit on the number of selectors of a part.

Grant the [earlier adaptive search](learning-guard-clauses-from-raw-implications.md#an-adaptive-search-for-a-common-horn-orientation) and its pair restrictions for Horn renaming. That separator used implications inside the local problem. Here the local problems need to handle nonbinary rows, arbitrary deletions of occurrences and changing assignments on their own names. The new test certifies the orientation before the first query and can drop some otherwise conflicting pairs.

## Reusing an interior search

Compile the list of **all** $`R_i`$ in the part using the [two-sign budget](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md) with a change at a failed branch. Keep occurrence indices. At the root and in each restriction retain every empty row's index as a blocker, then partition all other surviving rows and compile them even if the blocker list is nonempty. A satisfied row has disappeared entirely, with no blocker. Try a q-Horn chart on each piece. Otherwise split at the first name in the established order for which both signs' lists of pieces together strictly decrease the total price
```math
 P(e)=e(2e-1),\qquad e=\sum_i\max(0,|R_i|-2).
```
The sum defining $e$ uses the current piece and its current restricted lengths. Reject a compilation if no split works. The initial budget still bounds the number of splits since $P$ is superadditive, every committed split consumes at least one, and empty rows cost zero. A zero-price piece consists entirely of short clauses and admits the half-weight chart. Even a failed compilation takes polynomial work.

At a query keep just the active occurrence indices. A stored blocker list forbids its branch exactly when it intersects the active list. On every leaf use the stored q-Horn weights on just the retained clauses and the current pins as units. Removing rows preserves this certificate and units are allowed. At each split try exactly the signs compatible with the pins, taking a conjunction over the corresponding child pieces and their blocker test. This is exact by induction. Deletions may split a piece further but cannot connect disjoint pieces. Take a witness down successful branches, preserving all pinned names and filling any disappeared names. A branch with an active empty row can become necessary at the very next query. Simply storing the first failure would lose that possibility.

## A simultaneous orientation

Write $`h_a`$ for the raw bit deemed high on selector $a$. Call a signed literal helpful when it holds at high. Use 2-SAT on the $`h_a`$ to forbid the following pairs of simultaneous helpful literals on distinct names.

* Any two in one short selector clause or one gate $`G_i`$.
* Any one in $`G_i`$ and one in $`G_j`$ in the same part when the **signed literal sets** of $`R_i,R_j`$ are incomparable under inclusion.

A repeated literal needs one test against each other name. Opposite literals on the same name can never both be helpful. This is a sufficient, polynomially recognizable condition. Compare also a coarser test that drops the incomparability condition and checks every pair in each part.

Given any pins, initialize the selector bits to low. Include selector pins as ordinary units. Check pure selector clauses, then solve the interiors at the current word and the given private pins. On an interior failure take active tails in order of increasing size, breaking ties by occurrence. Keep a tail only if no kept tail is contained in it. The kept tails are incomparable and every active tail contains a kept one. Consequently the disjunction of the **gates of the kept rows** must hold in every feasible assignment at these pins. Indeed, if all those gates remain false then the new interior must satisfy every kept tail. That would also satisfy every formerly active tail, contradicting this failure. This argument needs only the current pins and does not transfer a conflict to a later, differently pinned query.

The failed clause, whether pure or obtained in this way, is false now and has at most one helpful literal. Every feasible word above the current one must raise that literal's selector. With no helpful literal there is no such word. Inductively every feasible assignment lies above the current word, so this gives exact failure or forces progress. After at most $`|S|`$ promotions one final check suffices. On success join the selected local witnesses and retain all free primaries. Rejecting a proposed orientation itself makes no assertion of unsatisfiability.

[`PrismHornSubsumption`](../lean/PrismHornSubsumption.lean) verifies `promotion`, `uniqueHead` and `noHead` without axioms. The premises specify a failed pinned interior, active covering occurrences, and an upper feasible word. The promotion proof extracts a missed signed row from the hypothetical interior and a rising selector in a kept occurrence. Forest construction, the orientation test and the sampler are separate arguments.

Traverse the original primary prefixes using these tests, including names that lose all their constraints. Each input word has its own marked completion. With $W$ such words the floor masses are proportional to $(1,W)$ after the tap inversion. Use the inherited [first replacement and thermal correction](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#the-returned-pair). The expected number of outputs visited is at most $`1+\log(1+W)`$ with one possible exhaustion test. The independent floor-zero call in the off-floor arm and the fair final bit are retained. This gives the exact normalized pair at the registered positive temperature and the earlier strict quarter variation guarantee for the short coin under its stated bound. Neither version needs $W$ as input.

## A growing refusal of the earlier readers

The [test](../experiments/check_horn_search_across_many_prism_selectors.py) uses $`k\ge4`$ selectors $`y_i`$ on a cycle. Include $`(z,-y_i)`$ for each $i$ and a directed implication triangle through $z$ and two more helpers. Thus $z=1$ is possible with every selector pattern. As usual a row denotes a disjunction and minus negates a literal.

For each edge $`b=y_i,c=y_{i+1}`$ take an independent [42-word cell](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale) with three groups $A,B,C$ of size three indexed from zero. The 27 core rows use one name of each group, all positive when the three indices sum to zero modulo three and all negative otherwise. Add
```math
 (y_j,A_0,A_1)\quad(j\ne i,i+1),\quad
 (-b,B_0,B_1),\quad(-c,C_0,C_1).
```
For each of $w$ independent private pairs $u,v$ add
```math
 (-b,-B_0,u),\qquad (-b,-u,v),\qquad (-b,-v,B_0).
```
At $b=1$ both private bits copy $`B_0`$. At zero both disappear. Use two more cells. In the first use $`(y_1,X_0,X_1)`$ on each group $X$. In the last use $`(-y_1,X_0,X_1)`$ on each group. On the positive instance only, negate $`A_0`$ in this last contact.

The deletion test always compiles. In a partly restricted core, all remaining ternary rows form a complete product with each side of size at most three. All other rows are short after removing selectors. If a product remains, splitting a bit on a smallest side leaves at most $2e/3$ excess on each sign. The sum of the two prices is strictly smaller than the old price, even ignoring further separation. This argument applies afresh after any earlier successful split. When a side empties all components have short rows only.

Use raw one as high on the $`y_i`$ and raw zero on the helpers. All the helpful off-edge contacts within a cell have the same signed tail. The two endpoint gates and all the extra private gates there are unhelpful. The special cells each see only one selector. These choices pass the static test. In contrast, if $H$ selectors have raw one high, the total number of helpful distinct selector names summed over the $k$ ordinary parts is
```math
 H(k-2)+2(k-H)=(k-4)H+2k>k.
```
Thus the coarser test fails for every orientation.

Let $T(a,b,c)$ count internal words of a core when the first pair of each group must have a one unless the corresponding argument is one. In lexicographic order the counts are $0,11,11,25,11,25,25,42$. This follows from the 42 assignments, each having a constant-zero and a constant-one group. The first special cell forces $`y_1=1`$ and hence all helpers are one. The last forbids that on the negative input. On the positive input its eleven choices have $A$ constant zero. An ordinary cell forbids exactly the case of both endpoints one and some other selector zero. This condition on the selectors is not preserved by coordinatewise majority. Take each endpoint alone and then all selectors together. So even with auxiliary names it cannot be represented by binary clauses, since taking majority of three witnesses preserves every binary clause.

Thus the permitted positive selector settings are all ones and all independent subsets of the cycle containing vertex one. For such a setting the marked weight is
```math
 42\cdot11\prod_{i=1}^{k}
 T\left(\bigwedge_{j\ne i,i+1}y_j,1-y_i,1-y_{i+1}\right)
 4^{w(1-y_i)} .
```
This product is a verification calculation. The reader only asks for extensions.

Take $w=k$. The input contains a full cell, ruling out q-Horn by the earlier row-sum test. The unique short component sees all selectors. Even the feasible words realize exponentially many visible patterns, by choosing any subset of a linearly large independent set away from vertex one and its neighbors. Each choice is seen in an individual gate. Hence the earlier [setting and effect lists](branching-on-few-visible-effects-of-many-binary-guard-assignments.md) overflow their literal-volume caps or decline earlier. The two-end test encounters $k$ ends. The [single-bit budget](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md) starts with
```math
 E=k(27+k+3w)+60.
```
On either sign of one selector or one private bit, ignore its incident ordinary cell if private and the two special cells. After a selector split, remove the two ordinary cells of its incident edges as well. Every other ordinary cell remains connected to every remaining selector through its contacts. At most one off-edge row per such cell was reduced. Thus a connected component with $E-O(k)$ ternary rows survives on both signs, too much for a decrease of the sum of prices. No empty clause occurs in that single step. On any helper, the true branch alone keeps all ternary rows connected and already costs the whole budget. This explains refusal for the stated algorithms. The specific example also admits direct reasoning once its cyclic cell structure is given.

## Checks and limits

* [All pins](../experiments/check_reopened_guard_branches_under_all_cell_pins.py) tests the eight gates of one cell at every one of $3^9$ private pin settings. Of 157,464 queries, 29,869 have extensions. At 7,261 pin settings removing rows restores feasibility from the all-active failure. Two opposite unit rows at a new test of the same core block both root branches. Removing either restores the other sign. Among 2,000 further deletion tests including an empty and a repeated row, 479 have witnesses.
* The growing tests compare every selector pin vector at $(k,w)=(4,0),(5,1)$ on both signs. At $(5,1)$ each scrambled service input has 38,934 labels and the pin requirement 125 exceeds the cap 16. The least unit-closed single cost is 116,946 against 110,215. At $(8,8)$ the positive 229-name, 543-row primary test gives fourteen selector settings and a 156-bit total. At $(4,0)$ the tested unit-closed price 63,084 is below 67,528. The unmodified reader still declines there. The adaptive orientation reset with the **new** deletion oracle already solves these unpinned examples from either constant initial orientation, even using full active conflicts.
* The [pinned comparison](../experiments/check_shrunk_conflicts_at_pinned_prism_guards.py) uses three selectors and the same helper triangle. Three cells induce $(1,-2,-3),(-1,2,-3),(-1,-2,3)$ as disjunctions via one contact per group. The fourth takes all three positive contacts against the **same** first pair of group $A$. Pin both bits of that pair to zero. Now all three selectors must be one. In the fixed learning order from raw high one, taking all active gates gives $(1,2,3)$ followed by the other three conflicts. Renaming fails after three resets. Keeping subsuming tails gives $(1),(2),(-2,-1,3)$ with zero resets. Both signed 20,088-label replays lift the resulting primary word. This tests the choice of conflict. A learner already granted shrinking can use it too. With three different tails in the fourth cell instead, the four cells with no pins exclude the even triples. No common Horn renaming of those four clauses exists, yet all ones works.
* On each [numbered run](../experiments/numbered_prism_joins_with_a_common_horn_orientation.py) at $(4,0)$ the reader received a **predecoded** canonical frame of 10,428,340 bundles, 32,931,434 unordered two-name observations and the tap. The repeated native templates were implicit. Both tap orders recovered the 30,492 service labels. The earlier pin requirement was 48 against 15, and the earlier two-selector entry declined. On each positive replay, `CheckBundles` checked lifts on 312,850,200 free names for the default and one completion at each of the three feasible selector settings. Their marked weights are 34,938,750 and twice 6,764,142, giving $W=48,467,034$. On each negative replay only the default survived. The calibrated upper bound on $q$ passed the short-coin check on all four runs. There was no thermal simulation.

The following commands reproduce the tests. Lean 4.19.0 was checked at mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
```sh
python3 -B experiments/check_horn_search_across_many_prism_selectors.py
python3 -B experiments/check_reopened_guard_branches_under_all_cell_pins.py
python3 -B experiments/check_shrunk_conflicts_at_pinned_prism_guards.py
python3 -B experiments/numbered_prism_joins_with_a_common_horn_orientation.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PrismHornSubsumption.lean
```

An extension test at every private pin can impose a stronger requirement than choosing all selectors first and deferring the interior search. The latter order does not follow just from these conflict restrictions.
