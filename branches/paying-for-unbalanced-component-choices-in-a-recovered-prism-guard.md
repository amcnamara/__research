# Paying for both signs of a switch in a measured prism

December 13 UTC · Family 947 · [Reader](../experiments/paying_for_unbalanced_branches_of_a_signed_prism_guard.py) · [Growing controls](../experiments/check_unbalanced_branches_of_a_signed_prism_guard.py) · [Numbered comparisons](../experiments/numbered_measurements_for_unbalanced_prism_guards.py) · [Lean budget](../lean/UnbalancedGuardBudget.lean)

The receiver can accept a branch that leaves **more than half** the original ternary constraints together on each sign. Charging the two forests jointly gives polynomial search and polynomial delay after acceptance. On a growing connected family, even fixing $o(m)$ primary bits on $m$ cells before the [previous half test](finding-balanced-branches-in-a-signed-prism-guard.md) cannot make that test accept a satisfiable residual. One sign edit takes the marked count from exponential to zero. The output guarantee concerns the two named bits. The number of marked words need never be computed by the reader.

## Input and reuse

Use the numbered double-split guard, its calibrated frame, unordered disjoint measurements with outcomes, and the two unobserved names. Grant the [numbered inversion](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py), the [signed gate parse and q-Horn extension test](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md), and the [rail permutation for either marker sign](finding-balanced-branches-in-a-signed-prism-guard.md#which-choices-must-be-computed). Require the parse and the unique unmarked default check to succeed. The parser gives a CNF with a list of primary bits, including bits that may now occur nowhere. Every satisfying primary word has a unique marked completion in labelled matching choices. The physical XOR is selected marker membership XOR the recovered inversion bit.

For a supplied component tree, grant [Dreier, Ordyniak and Szeider, arXiv:2202.08326v1, Lemma 1](https://arxiv.org/pdf/2202.08326v1#page=5). The dependence on depth and the targets of [Theorem 18 in that version](https://arxiv.org/pdf/2202.08326v1#page=19) leave the present growing-depth acquisition test to prove. We keep the previous balanced constructor as a first attempt. If it declines for lack of a balanced branch, restart from the original recovered CNF with the following rule. This preserves its accepted inputs regardless of ties in our search.

## A charge for both forests

For each connected component $H$ of the clause-variable incidence graph use
```math
e(H)=\sum_{C\in H}\max(0,|C|-2),\qquad
P(e)=e(2e-1).
```
Count clause occurrences, including repeated clauses. An empty clause closes a false forest. The empty conjunction is feasible. Try a full q-Horn chart first and store it on success. Otherwise $`e>0`$. In descending occurrence order, then increasing recovered name, test each variable $x$ by restricting $H$ to each of $x=0,1$. Drop satisfied clauses and delete false literals. Do not propagate extra units. Form the two component lists separately. Count a closed false branch as an empty list for pricing only. Accept the first split with
```math
\sum_{b=0}^1\sum_{J\text{ in the forest at }b} P(e(J)) < P(e(H)).
```
Commit the two lists and continue, without searching alternative trees if a later component fails. A decline says nothing about feasibility.

Write $`w_i`$ for the child excesses on both signs together. Each old split has $`2w_i\le e`$ and $`\sum_i w_i\le2e`$. Its cost is at most $`2e(e-1)\lt P(e)`$. Every strict drop in the sum of squares also works. If $`\sum_i w_i\ge e`$, subtracting the linear term preserves strictness. Otherwise use $`\sum_iP(w_i)\le P(\sum_i w_i)`$ by the nonnegative cross terms and strict increase on integers.

Let $E$ be the initial total excess and $L$ the total literal count. Treat the unexpanded frontier of any partial construction as leaves. Each committed split uses at least one unit from a total at most $P(E)$, so there are at most $P(E)$ such splits. The roots cost at most $L$ literals. Each split introduces at most $2L$ more, even if it creates many binary subproblems having zero budget. Thus the cumulative literal volume is at most $L(1+2P(E))$. This charges the permanent component lists on failed searches too. At any visited component, temporary trials run at most once per current name, each involving two restrictions and two incidence traversals. The chart check, list handling and all temporary work are polynomial in the recovered length, including the declared names. The second construction and evaluation use arrays in parent-first and reverse order, so a long descending path needs no recursion.

For given pins, add local unit clauses at chart leaves. They respect the saved weights. At a split require a permitted sign with every child feasible. Distinct children on that sign have disjoint supports. This proves exact extension by induction. Backtrace one choice, keep the external pins even on variables that disappeared, then choose zero for any other missing names. Traversing the binary tree of **original primary prefixes**, pruning only infeasible ones, yields every solution exactly once. There are only linearly many prefix tests to the first output, between consecutive outputs, and from the last output to exhaustion. The [vanishing-variable control](when-a-pinned-primary-disappears-from-the-guard.md) explains why enumeration directly on residual supports could bias the law.

## The returned pair

Use the [first replacement and exact positive-temperature race](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count). With $W$ marked choices against one default, survival of all first $j$ replacement trials has probability $1/(j+1)$. Expected work to obtain the floor bit is polynomial since the mean number of outputs visited is at most $`1+\log(1+W)`$, with one possible final exhaustion test. This works also at $W=0$.

For clarity let $D$ be the common logical floor multiplicity per choice, $q$ the registered positive activity, $B$ the number of compatible logical assignments times $q$, and $`h_b`$ the total off-floor weight at XOR $b$ relative to the floor. Under $`0\lt B\lt D`$ the two arms have masses $D,B$. The second arm requires an independent floor zero, then a uniform compatible logical assignment with positive excess $d$, accepted with probability $`q^{d-1}`$. The per-attempt success masses are
```math
\frac{D z_b+h_b}{(D+B)(1+W)},\qquad (z_0,z_1)=(1,W).
```
Repeating and choosing one output bit fairly restores the normalized physical pair exactly in expected polynomial time. The fixed-time version uses the inherited short coin under its tested tail bound. For $n$ recovered cycle names and $`q<2^{-N-n-2}`$ on $N$ spins it uses probability zero if $W=0$, otherwise $`3/4-2^{-n-1}`$. Since $`1+W\le 2^n`$, the joint error including heat is strictly below $1/4$. This does not sample a whole marked assignment uniformly.

## A connected family with an oversized child at every scale

A cell has three groups $A,B,C$ of three names apiece. For every $(i,j,k)$ from $`\{0,1,2\}^3`$ use one clause on $`A_i,B_j,C_k`$. All literals are positive if $i+j+k=0$ modulo three and all are negative otherwise. Each name occurs three times positively and six negatively. If a doubled q-Horn chart existed, summing the positive rows would bound the sum of the nine literal weights by six. The negative rows bound the sum of their complementary weights by six, yet the two sums total eighteen.

There are 42 satisfying words. Each has a constant zero group and a constant one group. Indeed, with no constant one group the three nonempty zero-index sets have no triple summing to zero. If any has size three this is impossible, and if two have size at least two their sum fills the three residues. In the remaining case the three one-index sets are nonempty, two have size at least two, and their sums contradict the negative clauses. Conversely, with no constant zero group the three one-index sets are nonempty and every choice of their entries must sum to zero. Each must be a singleton, contradicting the positive clauses. The count is six all-constant words and $`3\cdot 6\cdot 2`$ words with one mixed group.

Let $`U_0`$ denote a one-cell subtree. For $`t\ge0`$ make $`V_t`$ with three disjoint copies of $`U_t`$ as children and make $`U_{t+1}`$ with children $`V_t,U_t,U_t`$. Each internal node has one fresh switch $s$. For every descendant cell give it two links
```math
 (s,A_0,A_1),\qquad(-s,-B_0,-B_1),
```
where the letters in a link denote cell bits and minus indicates negation. The full input is $`U_h`$ for $`h\ge1`$ with $m=5^h$ cells. Modify only the links from the top switch $z$ to the first and last cells. At the first cell give $z$ three positive links, one using the first pair of each group. At the last cell give it three negative links, again one per group. For the satisfiable sign reverse the polarity of the first bit of the $A$ pair in that final link. These inputs have distinct proper ternary scopes, no pure name and connected incidence.

The first cell forces $z=1$. On the negative instance the last cell then forbids every constant one group. On the edited instance take $A=111,B=000,C=000$ throughout. Every other switch is free, and $C$ outside the last cell is arbitrary. The forced root prevents two complementary satisfying words in any sign gauge. The same edit leaves the common unmarked default.

Put $k=5^t$ and let $`a\ge27k`$ be the ordinary excess of $`U_t`$. Fixing ancestors leaves their links at most binary within individual cells. At $`V_t`$ each sign gives $(a,a,a)$ from parent $3a+6k$. At $`U_{t+1}`$ each gives $(3a+6k,a,a)$ from parent $5a+16k$, with two more rows at the very top. The large child exceeds half even with these two rows. But
```math
 2((3a+6k)^2+2a^2)<(5a+16k)^2,\qquad
 6a^2<(3a+6k)^2.
```
The first difference is $3a^2+88ak+184k^2$. The charged rule therefore succeeds at the current switch.

No unintended choice is needed. At an internal node with $`r\ge3`$ cells, any other decision leaves all surviving triples connected. The node's switch still joins every cell since its links there use disjoint pairs, and all remaining variables within a touched cell still occur in its complete tripartite core. Another switch touches at most $2r$ original triples and a cell name at most $9+r$. Either removes less than a quarter of the excess $`e\ge27r`$ on either sign. The two surviving costs together exceed $P(e)$. In a single cell with any prior restrictions, intact triples, if present, form a complete tripartite box of side lengths at most three. A name in the box removes at least one third on both signs. The two signs together contribute at most $8e^2/9$ to the sum of squared excesses. If there are no triples, the chart succeeds or the branch is closed. These checks allow all name tie orders, literal and row permutations and individual sign gauges.

## Why pinning before the old test does not rescue it

On the positive family even an adaptive procedure that first guesses primary values and then requires the old half rule on a satisfiable residual must touch every disjoint bottom $`U_1`$. Suppose that one survives untouched. Follow any satisfying assignment in the proposed half tree until the first decision inside that subtree. Such a decision is necessary because its untouched cells preclude a chart. Each outside link meeting the subtree contains two local bits, so no outside pin can shorten any internal triple.

If $`r>0`$ strict ancestor switches are still live, each attaches to all five cells. After any one proposed internal decision they still do, and they remain connected to each other. Every outside portion attached to the subtree is joined through one of those switches. Thus all surviving triples of the component stay together. At most $11+r$ of at least $151+10r$ disappear. If all ancestors are already fixed, the subtree is isolated with at most binary extras inside cells. Its own top switch fails the half rule by the large child above, and every other variable fails by connectivity. Hence the required initial choices number at least $m/5$. The input has $`O(m\log m)`$ rows and polynomially many labels. This excludes the logarithmic global pin allowance even when followed by the half reader. Likewise, every strong global q-Horn backdoor must touch all $m$ cells. Along a satisfying path the least component depth grows at least as $h$, since a decision leaves an untouched connected child with all its internal clauses. This argument uses the stated literal restrictions. It does not exclude more powerful simplifications.

The earlier exact-one residual pin test also has disjoint live rows. Take one arbitrary original triple per cell. For the first two failure literals the conjunction has the row containing its shared internal slack, output and the opposite of the second input. Setting the marked guard forces the final failure to zero, leaving its prefix unassigned. The slack occurs also in the first gate row, the output is used again in the last gate and the primary has other uses. Each chosen row is therefore nonprivate and survives. They use disjoint names across cells. A supplied description of this family already permits dynamic programming by the ancestor switch values. This is the independent count used below. The acquisition algorithm receives no such description.

## Checks and limits

* The [numbered check](../experiments/numbered_measurements_for_unbalanced_prism_guards.py) used the two [independently exhausted Fano controls](when-a-pinned-primary-disappears-from-the-guard.md) and the earlier single-cell refusal. For each tap sign it recovered the successor permutation from **only** $N$, shuffled pairs of numbered addresses with their measured bits and the tap addresses in a canonical predecoded bundle frame. A source edge ordinal identifies its variable, and the unique source with index zero modulo three in each final service row identifies the successor. The receiver regenerates and compares the entire multiset and the output addresses. One perturbed measurement was rejected. It then checks the decoded guard, every solution and the default through [the physical bundle checker](../experiments/packed_names_for_both_paths_on_the_six_regular_guard.py). All 110 assignments passed. The common floor factor is $`2^{9m'}3^{3+s}`$ for $m'$ labels and $s$ spare edges. The three spares of the single-cell input supply an extra factor 27 in **both** sectors. Each assignment also has the same free-lane multiplicity. The short coin used the valid bound $`q<2^{-7(2N+31)}`$ for its threshold check. The finite controls did not run the rare thermal race. The repeated native templates were implicit, with all occurring local private truth cases checked on both encodings. The large tests do not claim an explicit scan of billions of clauses.
* Per tap sign, each Fano input used 2,331 labels, 797,240 spins and 2,517,554 measured pairs. The physical floor counts after dividing out common factors were $(1,0)$ and $(1,10)$. The 4,374-label cell used 1,495,984 spins and 4,723,994 measured pairs and gave $(1,42)$. The older logarithmic pin test already accepts these finite cases. Its actual costs are eight of twelve and six of thirteen. The old half test declines.
* The [growing checker](../experiments/check_unbalanced_branches_of_a_signed_prism_guard.py) recovered signed CNFs from the actual labelled triples after scrambling the old variables, signs and orders. At height one it got 24,678 labels, 78 required pins against 15 and 6,524,375 marked words versus zero. The separate free-half reader also declined. Height two gave 134,460 labels, 408 pins against 18 and $783715843980121044792154450866573539$ marked words versus zero. Successful words lifted to labelled covers. At height three the check began at the signed CNF, with 1,187 primaries and 4,577 clauses. There were 33,134 and 33,136 committed splits at maximum depth eleven. These are not full numbered replays.
* All 24,381 partial assignments on the finite controls agreed with literal truth. The protected subtrees passed 1,551 first-decision tests. Both search rules decline a satisfiable four-by-four-by-four cell carrying both all-positive and all-negative rows per scope. Either value at any name retains 96 of 128 triples together. This test leaves higher-degree charges and general acquisition open.

[Lean arithmetic](../lean/UnbalancedGuardBudget.lean) proves `strictSquares`, `halfDrop`, `forestAccount` and `unbalanced` in namespace `UnbalancedGuardBudget`. The forest bound includes partial searches. Recognition, the SAT restrictions and the physical law are paper arguments with the Python controls above. Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reports `propext`, `Classical.choice` and `Quot.sound` on all four printed declarations.

```sh
python3 -B experiments/numbered_measurements_for_unbalanced_prism_guards.py
python3 -B experiments/check_unbalanced_branches_of_a_signed_prism_guard.py
python3 -B experiments/packed_names_for_both_paths_on_the_six_regular_guard.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/UnbalancedGuardBudget.lean
```

The result extends a polynomial-delay test for the designated guard. Arbitrary SAT, the conditional $P=BQP$ implication and $P$ versus $NP$ remain open.
