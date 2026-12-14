# Eliminating two-selector boundaries in a numbered prism guard

December 13 UTC · Family 947 · [Reader](../experiments/two_selector_boundaries_in_a_numbered_prism_guard.py) · [Growing tests](../experiments/check_two_selector_boundaries_in_a_prism_guard.py) · [All pins](../experiments/check_every_pinned_two_selector_projection.py) · [Numbered pairs](../experiments/numbered_prism_comparisons_at_three_pair_boundaries.py) · [Lean](../lean/TwoSelectorPrism.lean)

**Result.** On recovered signed guards with the separation below, an extension test can combine arbitrarily many constraints through the **same two selector names**. It recovers both names from the rows, constructs the permitted pairs again under each prefix and restores every required internal choice. The reader samples the two unobserved physical bits exactly in expected polynomial time. The growing example has unbounded component size, exponentially many different visible patterns and growing width for every strong q-Horn backdoor.

## Reuse and input

Use the [same measured guard](branching-on-few-visible-effects-of-many-binary-guard-assignments.md#recovering-and-using-a-list-of-effects) with either marker sign, the prescribed frame, the unordered comparisons and two unobserved addresses. Require the signed parse and the unique default check. Grant the [forbidden-pair projection for matching components](conditioning-on-forbidden-edge-pairs-in-a-bipartite-horn-host.md#a-polynomial-deduction-on-received-names), the [small-component cost tables](forests-of-jointly-projected-ternary-tests.md#exact-joint-projection), ordinary binary SAT and the [two-sign forest test](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md). Binary projection itself is an established operation. Here each feasibility table comes from the signed primary clauses under **current pins**. It need not be a matching relation, and the component can grow.

[Ganian, Ramanujan and Szeider, STACS 2017, Lemma 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol066-stacs2017/LIPIcs.STACS.2017.36/LIPIcs.STACS.2017.36.pdf#page=7) give a supplied strong-backdoor algorithm with exponential dependence on the treewidth of its torso. Their counting statement also needs a counting algorithm on the target class. Here the separator is discovered, the retained Boolean system is solved by implications irrespective of width, and the sampler needs extension rather than a counting oracle.

## Conditional tables

Keep earlier successes on the full input, then on individual connected incidence components if necessary. Inside a remaining component propose each set $S$ of names connected by the unit and binary clauses alone, and their union. Test each proposal as follows.

1. Require every clause lying wholly on $S$ to be short. Retain those clauses. Delete the names in $S$ from all other rows and separate the resulting nonempty rows by incidence, preserving their original copies. An attachment consists of the original rows in one such piece. Its ends are the distinct names of $S$ in those rows. Permit at most two ends, including attachments with just one end.
2. For every assignment to the ends of each attachment restrict its original rows and compile an ordinary two-sign forest. Require success of all compilations. Index each table by its actual ends. Keep the full initial list of interior coordinates even if some disappear in this restriction.
3. Given arbitrary pins, ask every compiled entry for a local witness at the interior pins. If a table is empty, the query fails. For each missing setting $(a,b)$ on ends $i,j$ append
```math
 (x_i\ne a)\lor(x_j\ne b).
```
Use a unit exclusion for one end. Solve all these exclusions, the retained rows on $S$ and the selector pins by 2-SAT. Read one witness at the selected entry in **each** table and join the disjoint interiors. Keep the pins on all unused names.

Every original extension gives allowed table entries. Conversely the combined binary solution has an available entry in each table and consistency on the only names the attachments can share. Thus a failure is proof of no extension for this query. Failure of a **compilation** only rejects that candidate. Unit tables, repeated boundaries and distinct witnesses at different prefixes are allowed. At most a linear number of candidates are tried, each with at most four forest compilations per attachment. Each attempted compilation, including failures, is polynomial by the existing price bound. No product of table sizes is enumerated.

Traverse prefixes of all primary names. Exact extension gives polynomial delay, retaining the number of completions even when some [private choices disappear](when-a-pinned-primary-disappears-from-the-guard.md). Use [first replacement with the original thermal correction](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#the-returned-pair). For $W$ marked completions the floor masses are proportional to $1,W$ in physical XOR order, after the recovered inversion. The expected number of marked outputs visited is at most $`1+\log(1+W)`$, with one possible final exhaustion test. The independent floor-zero test in the nonfloor arm and the final fair bit restore the exact normalized pair at the registered positive temperature. The fixed-time short coin retains strict joint variation below $1/4$ under its earlier checked tail condition.

## A growing family

Take $k$ selectors in a cycle with clauses $`x_i\lor x_{i+1}`$, indices modulo $k$. Let $k$ be a multiple of three, at least nine. Write $a,b,c$ for the three equally spaced selectors starting at the first. For every chord use a fresh [tripartite cell](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale). Its 27 core clauses on groups $A,B,C$ allow exactly 42 words, those having one constant-zero and one constant-one group. No core admits a q-Horn chart.

On an ordinary chord $x,y$ add $`(-x,-y,A_0)`$, using minus for negation. On each chord of the distinguished triangle use three rows $`(-x,-y,X_0)`$, one per group $X$. Give each distinguished chord a second cell with the three rows $`(x,y,X_0)`$. The pair of cells forbids both $11$ and $00$, since a constant-zero group must exist. Thus an odd triangle of inequalities makes the marked sector empty. For the positive instance change just the sign of $`C_0`$ in the negative-selector cell on $a,c$. Setting $a=c=1,b=0$ now works. At the edited cell, $`A_0=B_0=1,C_0=0`$ admits seven words. The two mixed settings at either endpoint pair impose no restriction in these contacts. On the first ordinary chord add $`(-a,-B_0,u),(-a,-u,v),(-a,-v,B_0)`$ with fresh private names. This copies $`B_0`$ at one and frees $u,v$ at zero.

Make each attachment large by appending another $r-1$ cells in series. Between consecutive cells with respective anchors $q,q'$ in their $B$ groups use fresh $u,v,w$ and one of the same two selectors $x$.
```math
\begin{aligned}
 &(-x,-q,u),\quad(-x,-u,w),\quad(-x,-w,q),\\[0pt]
 &(x,-q',v),\quad(x,-v,w),\quad(x,-w,q').
\end{aligned}
```
Use the earlier endpoint in numerical order except on length-two chords wrapping around the cycle, where the later one is used. Deleting the selectors leaves one connected piece along the entire chain. **Setting** them keeps just one triangle at each link. It ties two auxiliary bits to one cell, frees the other bit and leaves different cells independent. Each appended cell therefore multiplies every local count by 84. All four table compilations consist of separate cells with short additions. On a restricted cell the surviving ternaries form a complete tripartite box of side lengths at most three. Choosing a name in the box removes at least one third of those ternaries on each sign. This is the [existing cell calculation](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale).

### Why the earlier budgets fail

Write $M=k(k-3)/2+3$ for the attachment count. The initial excess is $E=M(33r-5)+15$. Use $r=k$ for the growing comparison. There is only one short component. Already on the positive source hold $a,b,c$ at $1,0,1$, put the neighbors of $b$ at one and vary any independent set of the remaining cycle sites, keeping all other selectors one. An independent set of linear size exists by greedily deleting at most three sites per choice. Every word so obtained extends. Every selector controls a length-two chord bridge, so the visible signs of the bridges distinguish all these settings. The earlier effect and assignment lists both exceed every fixed polynomial cap. Each pattern would charge $MrP(27)$, with $P(t)=t(2t-1)$.

At any first single-name guess, unit closure can fix at most three consecutive selectors, or touch only one attachment if an interior bit was queried. A zero selector forces its neighbors to one. It cannot force further selectors by cycle rows. Among three consecutive selectors at most one lies on the distinguished triangle. An ordinary chord with both ends set may force $`A_0`$ but this alone produces no unit in a core. Activated private triangles are binary equalities with no fixed anchor. An interior first guess creates no units because all rows touching an interior name are proper ternaries. Thus the remaining consecutive selectors still join all untouched chord pieces. On each sign, one connected child has excess at least
```math
 (M-3(k-1))(33r-5)=(1-o(1))E.
```
The two prices sum to more than $P(E)$ for large $k$. In the original binary background two chord ends can take any pair of values. Single-selector contacts and the cores also allow every singleton literal pattern before using the ternaries. Hence initial [binary implication cleanup](adaptive-implication-pins.md) leaves the rows unchanged. No stronger probing lower bound is required here.

### Width of alternative decompositions

For a strong q-Horn backdoor $S$, at least one variable in every base core must lie in $S$. Otherwise restrict by the positive witness on $S$. The untouched core still precludes a chart. If $t$ selectors are outside $S$, the other $k-t$ form a clique in the torso. Every selector pair meets at a binary or chord row. If $`t>0`$ all outside selectors are in one component of the incidence graph minus $S$, and every selected selector is adjacent to that component. For each chord between outside selectors, walk from its contact through the core to the first backdoor variable in this cell. These are additional distinct neighbors. There are at least $`\max(0,t(t-3)/2)`$ such chords, since the cycle contributes at most $t$ edges on those selectors. Hence a clique of size at least $k-3$ and torso width at least $k-4$ are unavoidable.

Even allowing a projected binary residual on the designated positive path requires a hit in the interior of each ordinary chord attachment. If one attachment is untouched, assign its first cell one of the three bit masks $7,57,449$ in order $`A_0,A_1,A_2,B_0,\ldots,C_2`$ from the low end. Each has $`A_0=1`$, and all bridge assignments can be extended inside that attachment. The majority on the cell has only $`A_0=1`$ and violates a positive core row. This contradicts majority closure of a projected binary formula. The same clique argument losing at most three special chords gives growing width here too. These comparisons leave other target classes and unrestricted algorithms open.



## What changes with a third selector

Here is a direct obstruction for the same projection rule. Give a cell three contacts, one per group, with clauses $`(\ell_X,X_0,X_1)`$. Given the three literal values in lexicographic order the numbers of cell extensions are
```math
 (0,11,11,25,11,25,25,42).
```
Indeed an all-zero triple leaves no possible constant-zero group. With at least one true literal, take its group zero and the others one. For a count, when one literal is true, its group must be zero. Of the other two at least one must be all ones, and the remaining group's first pair must be nonzero, giving $`2\cdot6-1=11`$. For two true literals, exclude the words with the first two bits of the remaining group both zero. Its value $000$ leaves at least one other group all ones, giving $8+8-1=15$ exclusions. Its value $001$ forces the other groups to be opposite constants and excludes two further words. This leaves 25. Thus the projected relation is precisely ternary OR, although all two-coordinate projections are full.

Use one cell per clause of a proper signed 3-CNF with at least one clause. Let the input variables be selectors and add a selector $z$ with clauses $`z\lor x_i`$ for all inputs. Add an implication triangle on $z$ and two new names. This gives one connected short component. After deleting this component each remaining attachment meets exactly the three selectors of one input clause. Choosing $z=1$ allows every original word. A marked completion exists exactly for a satisfying original word. On YES each clause gives at least eleven independent internal choices. There is still one explicit unmarked default.

Apply the existing [guarded three-cycle compiler](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md), retaining its registered temperature and the two output names. On NO the floor XOR has probability zero. On YES its probability is at least $11/12$. The [registered tail estimate](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#the-returned-pair) makes the thermal error below $1/128$ at the compiler sizes, padding if necessary. Even an absolute error of $1/4$ in each probability leaves a constant gap about $1/2$. A uniform polynomial quantum sampler within that total variation on the three-end class would give bounded-error quantum SAT decision. Under the **external** premise $P=BQP$ this implies $P=NP$. The general sampler has not been obtained. This is a restriction of the earlier SAT transfer, with a new limitation on each attachment.

The [three-selector check](../experiments/a_third_selector_at_each_prism_attachment.py) uses all eight signs on one triple, then flips the first literal of one clause. Each signed service representation has 39,420 labels. The exact marked counts are zero and 9,608,156,250. The two-end separation declines. The **earlier binary assignment list succeeds** at this finite size and the positive assignment lifts to a complete labelled choice. This control distinguishes projection failure from a failure of every available small-instance solver.

## Measured and signed checks

* On the permuted signed growth example with $k=9,r=1$, both 139,293-label service inputs need 443 pins under the earlier test against a cap of 18. The minimum unit-closed single price exceeds the budget of 1,461,195, the two-probe test rejects no sign, and the previous effect reader reaches the price limit on pattern 35. The new reader obtains 30 pieces. The projected cycle gains five binary exclusions on YES versus six on NO and supports twelve selector settings versus none. At $k=12,r=2$ on the signed clauses, 57 pieces leave 45 settings, and the earlier price stops at effect 150. This larger check invokes the actual projection and previous price computations directly.
* A separate [truth-table test](../experiments/check_every_pinned_two_selector_projection.py) agrees on all 59,049 partial assignments to ten names. There are 33,072 feasible pin choices and 25,977 infeasible ones, including a completely empty local table. Two pieces share the same pair, one uses only one name and one has no ends.
* For the [compact numbered check](../experiments/numbered_prism_comparisons_at_three_pair_boundaries.py) take a triangle of selectors $1,2,3$ with three binary links to selector 4 and the implication cycle through $4,5,6$ above. At each edge use a **single** cell. Put the two positive selectors against each $`X_0`$ and both negative selectors against each $`X_1`$. This requires unequal bits. On edge $1,3$ flip $`C_1`$ in its negative-selector row to allow $11$. For each edge also attach two fresh directed triangles controlled by its respective ends. Each copies one group bit at one and frees a private pair at zero. The unique positive selector choice is $101111$. Two cells have 42 choices, the edited cell has seven, and two private pairs disappear. Hence $`W=42^2\cdot7\cdot16=197568`$ versus zero without the edit.
* Both tap signs and both clause signs were checked from **predecoded** canonical frames of 6,740,896 bundles with 21,286,874 shuffled two-name observations each. The repeated native templates were implicit. The old pin requirement was 37 against 15. The earlier effect and free-half readers declined. The least unit-closed single price equals the budget 27,261, which requires a strict decrease. The new reader recovers the 19,710 labels and checks the default and all four settings of one disappearing pair when feasible, on 202,226,880 free physical names. Both private pairs were jointly checked in the primary experiment. The short-coin bound passed. No thermal race was simulated.

In [Lean](../lean/TwoSelectorPrism.lean) the declarations `present`, `reads`, `simultaneous` and `projection` in namespace `TwoSelectorPrism` are axiom-free. Given sound and complete tables for arbitrary fixed pins, `projection` proves the pair exclusions equivalent to simultaneous extension on any collection of pieces, including repeated ends. The code uses a direct empty-table test also for zero ends. The decomposition, local compilation, complexity and thermal transfer are separate proofs. Checked with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
python3 -B experiments/check_two_selector_boundaries_in_a_prism_guard.py
python3 -B experiments/check_every_pinned_two_selector_projection.py
python3 -B experiments/numbered_prism_comparisons_at_three_pair_boundaries.py
python3 -B experiments/a_third_selector_at_each_prism_attachment.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TwoSelectorPrism.lean
```

Many selector names can still admit a common orientation making all projected constraints Horn. This requires separate acquisition and a local oracle valid even when some of the crossing rows disappear.
