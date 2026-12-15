# Bisecting the remaining implications on a hidden parity presentation

December 15, 2026. Family 947. **The hidden deletions may be distributed arbitrarily.** Bounded monomial blocks and zero affine part still permit fixed-parameter witness search in the hidden deletion count and block order. There is no need to name the second deletion in each component. When a long chain must cross a deletion, a midpoint test at one less unit of budget leaves at most one unresolved half.

## Input, output and comparison

Use the [single mixed quadratic map](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and its [at most six old readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). Give [`public`](../experiments/bisecting_the_residual_implications_of_hidden_parity_gates.py) the physical dimension, spanning equations and bounds $k,d$. In one reading on $n$ old bits assume the following.

* Every occurring scope of the maximal recovered list $H$ has two forbidden corners, agreeing just at the selector setting $`x_i=b`$. The sum of the two indicators is the product $`[x_i=b](x_u+x_v+e)`$ over $`\mathbb F_2`$. The product vanishes exactly when the pair of clauses holds.
* There is a sublist $F$ spanning the same indicator space and a low setting $z$ such that every corner of $F$ agrees with $z$ at most once outside a set $B$ of at most $k$ deleted sites. The receiver does not get $F,z,B$.
* Join the two quadratic monomials in each product. Each connected block $W$ has at most $d$ monomials, hence touches at most $d+1$ sites. The span of the products contains no nonzero affine function.

For input length $L$ the deterministic algorithm returns a checked physical zero or exclusion, with running time at most

```math
 (4d+6+2\lfloor\log_2(2n)\rfloor)^k\mathop{\mathrm{poly}}\nolimits(L).
```

This is fixed-parameter time. For instance for $`k\ge1`$, $`(\log_2(2n))^k\le k!(2n)/(\ln 2)^k`$ by the exponential series. The same search cap applies to rejected or unsupported readings, which can return OPEN. The proof allows any additional pins on old variables of the promised reading, in which case the budget need only count deletions still free.

The [previous joint charge](two-hidden-deletions-at-one-repeated-parity-target.md) spends a polynomial list of offers once. Repeating that per exceptional component could put $k$ in the input exponent. I checked explicit renamable Horn deletion, strong Horn and binary backdoors, implication reachability and the [multivariate quadratic comparisons](recovering-choice-paths-after-every-parity-is-eliminated.md#why-the-usual-algebraic-comparisons-give-different-costs). Grant [Gaspers and Szeider, Lemma 1, Claim 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=13) on the explicit clause graph, and the [earlier explicit and heterogeneous backdoor comparisons](charging-a-parity-split-with-a-third-pinned-selector.md#input-and-earlier-costs). Here the deletion promise applies to an unknown spanning sublist. Grant [Aspvall, Plass and Tarjan, 1979, Theorem 1](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf#page=2) on strongly connected components of the binary implication graph. The needed extra step is to trace measured arcs through hidden clauses despite auxiliary unit requests. This is a witness tool. Priority is open.

## What can be requested locally

Call a product hidden if **both** its corners occur in $F$. Two distinct facts about the span matter.

1. At least one corner of every scope occurs in $F$, by the coefficient of the cubic monomial on that scope.
2. Each measured product is a sum of hidden products from its own block. In an expansion through $F$ cubic terms cancel scope by scope, so only pairs occur. Outside the block, quadratic terms cancel separately. Their sum is affine in the product span and hence zero.

At a node propagate all measured clauses to unit closure, refuting on contradiction. Call an unset site free. In each block $W$ take the remaining binary clauses $`E_W`$ and request a unit disabling the trigger of every product with **three free sites**. Write $`D_W`$ for these units. The binary clauses arise from a fixed active selector giving an endpoint parity, or a fixed endpoint leaving one conditional implication. Other products are settled by propagation. Keep both arcs of each binary clause, including the contrapositive.

These units are trial restrictions. A solution to their union and all binary clauses supplies an actual word. An inconsistency involving the units by itself does not prove exclusion.

**Local low test.** If the block has no free deletion, keeping its pins and assigning low to every free site satisfies $`E_W,D_W`$. Indeed every remaining hidden clause of this block has at least two free sites, so cannot forbid this setting. This kills the hidden products, hence all products of the block. For a product with three free sites, a trigger at low would imply that the endpoint parity holds at low. Each forbidden corner would then agree with low at the selector and at one endpoint. Even one such corner in $F$ is impossible by the deletion property. Fact 1 is needed here.

If any binary system by itself is inconsistent, refute. If $`E_W,D_W`$ is inconsistent, try the free sites of that block as individual splits. At least one is a deletion. Otherwise list **all literals forced** by the local system, remembering their block of origin. Drop every local binary clause incident to such a forced site. Retain the forced literals as requests. This preserves the trial solutions. A removed clause either already has a true literal among the forced bits or forces the other one. The remaining binary arcs are actual measured implications, valid without any trial units.

## Which paths survive the hidden presentation

Let $`E'_W`$ be the binary clauses arising from hidden products of the block. Under the same propagated pins,

```math
 E'_W\land D_W\quad\Longleftrightarrow\quad E_W\land D_W .
```

Indeed the left side kills all hidden products and therefore all measured products by fact 2. The other direction uses inclusion. This does not require a satisfying word for any other block.

**Implication lemma.** Let a satisfiable binary system with units entail $`p\Rightarrow q`$. Assume there is a model with $p$ true and another with $q$ false. Then $q$ is reachable from $p$ using only binary arcs. To prove it, in the second model set all literals reachable from $p$ true and their complements false. The first model certifies consistency of these changes with each other and with the units. No implication can fail. A newly true tail reaches its head, and a newly false head forces its tail false by the contrapositive. The new model has $p$ true. If $q$ was not reached, it still has $q$ false, a contradiction. The [Lean declaration](../lean/HiddenArcsAfterDisablingFreeParityProducts.lean) `connects` checks this splice under decidable reachability.

Apply this lemma with the hidden binary clauses and the same units to a retained measured arc. Both hypotheses hold since the two sites are locally unforced. Every vertex of the hidden path is also locally unforced. It is true in the first model and false in the second. Hence the path survives the same removals. Consequently the union graph $G$ of retained measured arcs has **exactly the reachability of its retained hidden subgraph**, including for paths passing through many blocks. The subgraph is never reconstructed.

## Paying at the middle or the ends

If $G$ alone is inconsistent, refute. If all requests are jointly consistent with $G$, solve the binary instance and check the lift. Otherwise some requested literal reaches the complement of another request, possibly in zero steps. Indeed close the requests under the arcs. If two complementary literals appear, reverse one of the paths by contraposition. If the closure is consistent it can be imposed on a model of $G$ by the same splice, giving an extension.

Contract strongly connected components of $G$. Between the two specified components take a **saturated chain** in the reachability order, so no other component lies strictly between consecutive ones. The implementation repeatedly chooses a strict successor still reaching the destination with maximum number of reachable literals. Include the two endpoint components even if they coincide.

Either a block issuing one of the two requests touches a free deletion or some site represented anywhere in the chain is a free deletion. Otherwise the two requests hold at low by the local low test. Every hidden binary clause along the chain holds at low since neither free site is deleted. Inside a component, hidden paths connecting its literals stay inside it. Between two consecutive components a hidden path cannot visit any third component, by saturation and the reachability equality. Thus the first request forces the opposite of the second at low, a contradiction. Arbitrary shortcut arcs would not provide this guarantee.

Try this procedure with $r$ units of budget remaining. If $r=0$ and a split is needed, abstain. All trial calls below use $r-1$.

1. Choose a representative literal in the middle component of the chain. Try both truth values. Any verified word works. Two exclusions refute the current restriction. Two inconclusive answers end the midpoint test.
2. For one inconclusive answer and one exclusion, keep the inconclusive value as a pin. If it is true, propagation fixes all sites represented in the suffix from the middle onward. If false, contraposition fixes the prefix through the middle. Keep only the other, strictly shorter half. Repeat with the **same parent budget** and the accumulated pins. No more than half of the preceding chain remains.
3. If this fails to settle the node, go back to its original pins. Try both values of each free site of the two issuing blocks, one at a time. For a local conflict use just its own block. Only exclusion of both values of a single split certifies exclusion. Abstain if still unresolved.

Soundness uses only the actual pins and verified words. Retaining a pin in step 2 loses no solution because the other sign was refuted. For completeness suppose at most $r$ deletions are still free. If the chain contains one, at least one of the two signs at its midpoint propagates to it, or refutes. The induction hypothesis ensures a conclusive answer on that side. Any inconclusive side therefore still has a deletion in the shorter half, since otherwise it too would have paid. This applies to each later midpoint with the accumulated pins. Thus a chain hitting a deletion settles the node. In the remaining case an end block contains a deletion, and its individual split settles both signs. This proves completeness by induction on $r$. Testing a local conflict is the same individual-site argument.

There are at most $2n$ components. A node spends at most $`2(1+\lfloor\log_2(2n)\rfloor)`$ recursive trials on midpoints and $4(d+1)$ on the ends. Local forced values and all graph operations take polynomial time. The smaller budget, including on guesses that do not really fix a deletion, gives the stated cap. No factor depending polynomially on $n$ is repeated at every level except through the logarithm.

## Tests that distinguish the hypotheses

Run `PYTHONPATH=experiments python3 -B experiments/check_many_unlocated_deletions_on_two_linked_parity_paths.py` at `b7fd56da6`. The [checker](../experiments/check_many_unlocated_deletions_on_two_linked_parity_paths.py) verifies the retained hidden paths separately from the verdicts.

**A missing arc before removing forced vertices.** Use old bits $a,b,c,d$. At $b=0$ demand all pairwise equalities among $a,c,d$. In addition at $d=1$ demand $`a+c=1`$. Omit just the forbidden setting $`(a,b,c)=(0,0,1)`$. The other two equality products restore that pair sum. With low word $`(1,1,0,1)`$ and deletion $d$ the remaining corners pass. Pin $c=1$. The measured arc from $a=0$ to $b=1$ has no hidden binary path. The disabling request from the free equality on $a,d$ already forces $b=1$. Keeping the forced literal and dropping the incident arcs gives exactly the distinction used above.

**A long implication chain.** At the old pin $h=0$ produce $`x_0\Rightarrow x_1\Rightarrow\cdots\Rightarrow x_{m-1}`$. For $`j\lt c`$ the trigger $`x_{j+1}=0`$ requires $`x_j=h`$. For $`j\ge c`$ the trigger $`x_j=1`$ requires $`x_{j+1}+h=1`$. Delete just $`x_c`$ and take lows one on $h$ and the strict prefix before $c$, zero on the strict suffix.

At $`x_0=0`$ require inequality of a private pair whose two bits must both equal $`x_c`$ at $h=0$. Give those private bits opposite lows. For each $`j\gt c`$ require equality on a new private pair at $`x_j=1`$, with equal lows. On NO replace the last such test by inequality, with both its private bits again tied to $`x_c`$ at $h=0$ and opposite lows. Thus $`x_0`$ is forced true and the entire chain must be true. The NO sign forbids this. These are trials with a supplied pin. The other value of $h$ is outside their decision.

The displayed ordering puts the two extreme bits first. The solver obtains a chain of length $m$, and the two issuing blocks miss the deletion. On YES with $c=3$ the midpoint counts at $`m=15,31,63,127`$ are $`2,3,4,5`$, respectively. The last run discards four refuted half choices while carrying one unresolved restriction forward. On NO a single midpoint suffices. Both signs were checked also with the deletion in the middle and at $m-3$. The maximum monomial orders are five on YES and seven on NO.

**Two linked chains.** Use two separate pairs of deleted targets and the old [three controls forced to zero](one-hidden-deletion-along-a-long-parity-path.md#a-long-conflict-and-a-failure-with-two-deletions). At zero the third control demands opposite values on each target pair. The other two controls activate consecutive equalities along each chain of $m$ selectors. On the left each selector at zero demands equal targets, and at one demands equal private bits. Reverse the selector polarity on the right. Require at a selected left one that a selected right bit equal the third control on YES, or its complement on NO. This gives a binary implication after the control pin. All selectors must be one on the left and zero on the right. They have lows zero on the left and one on the right. Deleting the three controls and two pairs costs seven sites. At length $31$ with positions $1,29$ and the reverse, setting the left targets opposite propagates to all $62$ chain bits, whereas starting at the right on YES fixes only $31$. The order before mixing gives four nodes on YES and nine on NO.

## Comparisons on the physical equations

Print the linked example with $m=4$, seed $165$ and either zero or eight of the [prime controls sharing a deleted endpoint](two-hidden-deletions-at-one-repeated-parity-target.md#public-input-and-comparator). The [received sparse rows](../experiments/reading_triangle_components_before_a_physical_pin.py) give the old site names and the activated corners, from which the reader takes the sorted maximal closure. Each returned word is checked on every original equation. The following are search nodes, with the selector-width comparison capped at depth eight.

| Controls | Answer | Physical bits | Equations | Chain search | Previous one-pair search | Width search |
|---|---|---:|---:|---:|---:|---:|
| 0 | YES | 167,044 | 186,643 | 177 | 19 | 34 |
| 0 | NO | 167,044 | 186,643 | 417 | 265 | 49 |
| 8 | YES | 1,026,084 | 1,143,563 | 8 | 10 | 3 |
| 8 | NO | 1,026,084 | 1,143,563 | 29 | 11 | 7 |

Explicit Horn deletion succeeds on the first two and refuses the last two at the hidden budget of seven. The previous one-pair search gives correct answers on these trials outside its guarantee. The width reader also handles all four. Width grows with the chain length or number of controls.

For an actual earlier abstention, use five selectors for each of two separate target pairs. On zero each selector requires equality of its target pair. On one it requires equality of its private pair. Link two private pairs across the groups by a fresh selector at one. With four target deletions and all lows zero this admits the easy zero setting. The one-pair search stops undecided after $167$ nodes. The new search returns a verified word in $65$ on $70636$ physical bits and $79071$ rows. This is a change to that branch rule only.

The general affine entrance independently gives exclusion on $204$ bits and $238$ equations and a verified word on $346$ bits and $401$ equations. In a separate generated comparison, $674$ accepted lists with $4$ through $9$ old sites gave $592$ positive and $82$ negative decisions. Of those lists $335$ placed at least three deletions in one component. Exhaustive truth tables checked $6740$ trials including restrictions. All $5312$ retained arc checks passed, including eight without a direct hidden copy. Among removed arcs $52$ had no hidden path before imposing the units.

A clean archive passed the new suite and the previous $1562$-list comparison. At `508186b70` run `lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/HiddenArcsAfterDisablingFreeParityProducts.lean`. The splice theorem reports no axioms. The block representation, branching proof and physical lifting use the mathematical arguments above and the cited entrance. No general class implication follows.
