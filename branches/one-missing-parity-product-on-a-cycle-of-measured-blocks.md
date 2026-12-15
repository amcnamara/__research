# One missing parity product on a cycle of measured blocks

December 15, 2026. Family 947. **A single missing equation can be paid for without locating it.** The [search](../experiments/counting_nonlocal_blocks_in_public_parity_search.py) does not preassign the union of the affine supports. The cost can stay bounded as a function of the deletion budget on a long cycle even when that union contains arbitrarily many free bits.

## What the ranks certify

Use the [mixed quadratic input and paired maximal reading](localizing-the-original-affine-residue-before-a-parity-split.md#input-and-theorem). The input to `public` consists of the physical dimension, spanning rows and bounds $k,d$. For some reading require the following.

* Each occurring scope of the maximal list $H$ has two forbidden corners, agreeing only at a trigger $`x_i=b`$. Their sum as Boolean functions over $`\mathbb F_2`$ is $`[x_i=b](x_u+x_v+e)`$. Join the endpoints $u,v$ in the graph on sites. A product vanishes exactly when both corners are avoided.
* Some spanning sublist $F$ of indicators admits low settings $z$ and at most $k$ deletions $B$. Each corner of $F$ agrees with $z$ at most once outside $B$. Each endpoint component, including an isolate, contains at most one deletion.
* Join the quadratic monomials $`x_i x_u`$ and $`x_i x_v`$ for each product. Each connected block $W$ has at most $d$ monomials, hence touches at most $d+1$ sites.

Let $`Q_W`$ denote the span of all measured products in $W$ and $`T_W`$ the span of its hidden products, those with **both** corners in $F$. Take the entire polynomials including their constants. The sums of these two systems of spaces are the same space $Q$. Indeed expansion through $F$ must cancel the cubic monomial of each scope separately. Call $W$ deficient when the inclusion $`T_W\subseteq Q_W`$ is strict. Write $`\ell`$ for the number of deficient blocks and $Z$ for the union of their sites. Then

```math
 \begin{aligned}
 |Z|&\le(d+1)\ell,\\[0pt]
 \ell&\le\sum_W(\dim Q_W-\dim T_W)\le\sum_W\dim Q_W-\dim Q=t,\\[0pt]
 t&=\sum_W\dim(Q_W\cap\mathrm{Aff})-\dim(Q\cap\mathrm{Aff}).
 \end{aligned}
```

The inequality uses subadditivity of dimension. The identity follows by projecting onto quadratic terms, which have disjoint coordinates in distinct blocks. In particular a deficit computed on just the homogeneous quadratic parts would always be zero. Elimination computes $t$ without any hidden information. Neither $Z$ nor $`\ell`$ is needed as input.

On an input of length $L$ a checked physical word or exclusion costs at most

```math
 (8d+12)^{k+(d+1)\ell}\mathop{\mathrm{poly}}\nolimits(L).
```

One can use the public bound $t$ in place of $`\ell`$. Run the [at most six readings](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) in order of increasing budget $`j=0,1,\ldots`$ for missing blocks. Skip readings outside the paired and order bounds or with $`t\lt j`$. A consistent promise suffices on just one reading. A cap below the needed budget can leave the reader undecided.

Grant the [archived local-rank inequality](the-hidden-horn-budget-after-merging-affine-copies.md#local-rank-and-global-cancellations), [Gaspers and Szeider, Lemma 1, Claim 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=13) on explicit clauses, and the affine elimination, propagation and component comparisons in the [previous calculation](localizing-the-original-affine-residue-before-a-parity-split.md#input-and-theorem). The question here is whether a hidden deficit can be charged on **both** children at a bounded public choice list even if no deficient block can be identified. No priority or general complexity class claim.

## Charging a pin with no guessed component

Keep the [same request tests](localizing-the-original-affine-residue-before-a-parity-split.md#search-on-one-initial-assignment) on the original blocks. Start with no pins and no paid endpoint components. Propagate every measured clause to unit closure at each node. For the proof, each paid component has its unique deletion fixed. Arbitrary additional pins are allowed anywhere.

* Request that each free unpaid selector disable each of its products having a free endpoint.
* Request the parity on two free unpaid endpoints of every fixed active selector. By propagation, a fixed active selector cannot have just one free endpoint.

If one block's requests are inconsistent, offer every unpaid site of that block. Otherwise check the graph of all requested parity edges on free unpaid sites. An odd offset cycle proves exclusion under the current pins. Two conflicting disabling requests on one parity component $X$ in an endpoint component $C$ give another list. Offer all sites in $C$ of their two issuing blocks and any one representative of $X$. Include already fixed sites of those blocks.

At each offer try either of two operations. **Mark** the endpoint component and fix the offered site within a budget of $k$ such operations. Alternatively **only pin** the offered site, if free, within a separate budget of $`(d+1)j`$. Try every feasible bit for each operation. Return any verified word. Outside a direct contradiction, an exclusion needs all feasible values of a single operation to refute. Abstain if the budget runs out and no test is conclusive.

For completeness use $`j=\ell`$. Every extra pin in the proof newly fixes at least one site of $Z$ on every surviving child after propagation. That site can depend on the hidden presentation. Marking fixes a deletion in a fresh component, possibly one already fixed by propagation. The [formal bounds](../lean/PinningTheEndpointsOfAnUnknownParityLink.lean) `activeSites` and `pinCredit` check the union inequality and strict decrease of the remaining sites after a propagated pin. Here is why the operations exist.

**Local conflict.** A deficient block has a free unpaid request site, which can be pinned alone. In a full block the local representation of each product through hidden products is exact. Suppose no offered site is a deletion. Set free bits low and honor current pins. Every free hidden selector of this block is undeleted and therefore disabled. Indeed a low trigger in a hidden product would require both endpoints deleted. A fixed active selector has either two fixed endpoints satisfying its parity or two free undeleted endpoints, necessarily aligned at low. Thus all hidden products vanish, and so do the measured ones.

The disabling requests also hold. In any full block a measured trigger in $C$ must be high if its block touches no deletion in $C$. Each block meets a single unordered pair of endpoint components, possibly the same one twice. Compare the unrestricted low word with the word flipping one target endpoint. For a crossing block hidden selectors in $C$ are disabled at both, and hidden pairs in $C$ stay aligned. In an internal block, flipping one site cannot activate a disabled selector and break its aligned parity at the same time. Local spanning forces both evaluations of the measured product to vanish, ruling out a low trigger. The comparison ignores current pins. It uses no global affine equation. This proves local consistency under the supposition, so a true deletion must be available to mark.

**Conflict on a path.** If an issuing block is deficient, pin that request's free selector alone. If a requested edge of $X$ lies in a deficient block, pin the representative alone. Propagation fixes all of $X$ on both surviving branches, including a previously free site in $Z$. No search along the path is required.

Otherwise mark a deletion of $C$ in an issuing block if present. If absent, both requests ask for low. Suppose $X$ contains no deletion. For each edge of $X$ take a solution to the requests of its own block. Keep all pins, assign free unpaid sites according to that solution but overwrite $X$ at low, and put free paid sites low. Each free hidden selector is disabled or has both targets fixed at satisfying parity. For a fixed active selector the targets are fixed, free paid, both in $X$, or both outside $X$ and free unpaid. In the middle two cases they are undeleted and aligned at low. In the last case they satisfy the local request since no requested edge leaves $X$. Thus all hidden products vanish and the measured edge holds at low. Applying this separately to every edge contradicts the conflict. So $X$ contains the deletion, and marking its representative fixes that deletion by propagation.

If the requests agree, take a simultaneous assignment to the free unpaid sites. All deletions are fixed. Free paid sites at low then satisfy every hidden product. In particular a free unpaid selector before this assignment either disabled its product or already had two fixed compatible targets. The [greedy completion by unit propagation](one-hidden-deletion-along-a-long-parity-path.md#completion-and-sound-exclusion) finds an extension without $z$ since each surviving hidden clause still has at least two free bits and cannot forbid their low setting. The lifted word is checked on all measured equations. Wrong guesses can produce an abstention but cannot certify a false verdict. Each node offers at most $`2(d+1)+1`$ sites with at most four children apiece. This proves the cost, including the case $t=0$ with arbitrary original affine rank.

## A cycle with an unknown missing term

The [checker](../experiments/check_a_missing_gate_on_the_measured_square_cycle.py) uses $`m\ge4`$ pairs $`X_i,Y_i`$ indexed from zero. At each step $`0\le i\lt m-1`$ use $h$ alternating between $a,b$. At $h=0$ require the two horizontal equalities and at $h=1$ the two vertical equalities in the square with columns $i,i+1$. The four products sum to $`P_i+P_{i+1}`$ with $`P_i=X_i+Y_i`$.

Connect $`X_0,y,Y_0`$ and $`X_{m-1},w,Y_{m-1}`$ by two links each. For a link $u,v$ of prescribed low $l$ introduce private $r,s$. Each of $u,v$ at $1-l$ requires $r+s=1$. Each of $r,s$ at one requires $u=v$. The four products sum to $u+v$. Give the left links low zero. In the closed case give the right links low one. In the open case remove the last right link and give the remaining one low zero. Use the earlier [eight control triangles](one-hidden-deletion-along-a-long-parity-path.md#a-long-conflict-and-a-failure-with-two-deletions) forcing $a,b,c$ to zero on YES and excluding all settings on NO. On YES the constant zero setting on the ladder extends. Choose opposite private bits as needed.

Delete $a,b,c$ and the first private bit of each link. On the closed input choose any $`0\le j\le m-3`$, delete $`Y_{j+1}`$ and omit just the forbidden corner $`(h,X_j,X_{j+1})=(0,0,1)`$ of step $j$. Put both rails low zero up through column $j$ and low one after it, with $w$ low one and all other lows zero. The remaining horizontal corner agrees with neither low endpoint. The other misaligned horizontal equality has a deleted endpoint. All vertical pairs are aligned, and each link has its prescribed endpoint lows. For the open case use all corners, all lows zero and optionally delete $`Y_1`$. These choices satisfy the hidden promise with $`k\le8`$. The sites $a,b,c$ belong to distinct endpoint components, the rail deletion belongs to another and each private pair is separate.

Each square or link has its own cycle of four quadratic monomials. Consecutive horizontal squares use different selectors. The triangles contribute only forests of order at most nine. Thus every affine relation comes from summing whole squares and links. The consecutive $`P_i+P_{i+1}`$ are independent. The two left links add two ranks, since their sum is $`P_0`$, and the first right link adds another via $w$. The last link is dependent, giving a unique relation across the closed cycle. Hence both versions have affine rank $m+2$ on $2m+2$ sites, with $t=0$ open and $t=1$ closed. The original affine restriction tests $`2^m`$ settings to exclude on this reading.

In the closed case the sum over the whole cycle is identically zero. This recovers the omitted product and then its missing corner. Its own block is deficient because the sum within that block has a nonzero affine part. No further corner enters. By cubic terms its scope must occur. Its difference from the listed corner has quadratic coefficients recording exactly which bits differ, in complementary monomial positions. Within the scope only the two monomials of its product lie together in one block. Even parity on every block therefore permits just the listed alternatives.

**The location need not be readable.** The relation among $`8m+24`$ corner indicators also holds after linearizing all old monomials. Following the [identical-coefficient construction](how-many-horn-exceptions-can-the-hidden-cubic-span-conceal.md#prime-clauses-and-identical-public-coefficients), replace the inactive row at the omission by the sum of the cycle rows and simultaneously use the sum of their slack coordinates there. Both operations are invertible. This produces a full presentation. Repeat at any other omission for a presentation with that corner absent. The same public system admits all these explanations under the allowed input and output mixing. The verification reconstructs the producer permutation solely to check the row changes. It compares every affected row at all $29$ positions on each of the two closed inputs for $m=31$. The argument allows general affine mixing, even though the timed reader on these large inputs uses a [structured subfamily](../experiments/reading_triangle_components_before_a_physical_pin.py).

**A conditional conflict isolates the charge.** On the closed YES case pay and pin $a,b,c$ to zero. The active horizontal component of $`X_0`$ contains the entire first rail. The two end links request opposite disabling values. The offered sites are confined to that rail and $y,w$. Each value of every offer survives unit propagation and misses the true deletion $`Y_{j+1}`$. Yet pinning any site on the rail fixes both horizontal endpoints in the deficient block, on either branch. The checker tests all those pins at lengths $5,8,31$ with omissions near both ends and in the middle. This is a test of the request and unit rule. Joint affine elimination can propagate more.

## Measured checks and limits

At signed `0f5b573dc` run `PYTHONPATH=experiments python3 -B experiments/check_a_missing_gate_on_the_measured_square_cycle.py`. The large cases recover the old bits and corners from the sparse physical rows, then compute the maximal corner closure. Each returned word is evaluated on the original equations. The table counts search nodes in the recovered order for exclusion and witness respectively. The final column allows the displayed deficit, including the extra pin operation, in a single trial. Earlier zero-budget success would stop iterative deepening immediately.

| Length and type | Physical bits | Equations | Initial support method | No extra pins | Full allowance |
|---|---:|---:|---:|---:|---:|
| 5 open | 83,034 | 92,913 | 196 / 3 | 17 / 3 | 17 / 3 |
| 5 closed | 96,804 | 108,283 | 420 / 3 | 27 / 6 | 49 / 7 |
| 31 open | 1,097,554 | 1,223,133 | not run | 15 / 4 | 15 / 4 |
| 31 closed | 1,172,268 | 1,306,311 | not run | 15 / 6 | 27 / 7 |

The successful long-cycle searches in the last two columns can avoid the conditional conflict by other choices. For an actual change at a fixed budget use `physical_trap`. First let $u,v$ at one require $t=y$, and $t$ at zero or $y$ at one require $u=v$. Remove just the corner $`(t,u,v)=(0,1,0)`$. Add a full link of low zero on $u,v$ with private $r,s$. It supplies the missing affine sum $u+v$. Add separate equality targets for $t$ at one, $u$ at zero and $r$ at zero. The hidden deletions are $u,r$ with all lows zero. In sorted recovered order on $3384$ physical bits the rule without extra pins abstains after $21$ nodes. The new operation finds a word in three nodes and all $3838$ equations vanish. This changes a specific branching rule. Initial affine restriction is cheap there too, and the all-zero old assignment works.

The general affine reader also lifts a word on a separate $204$-bit, $238$-row import example. Exhaustive truth checks on $1855$ generated admissible lists give $1659$ words and $196$ exclusions. Of these, $438$ have positive public deficit and $332$ have a deficient hidden block. In $342$ trials the actual count is smaller than the public bound. The checker inspects $19402$ surviving extra-pin transitions at the proposed charge. A clean signed archive passed this suite and the previous $2552$ cases. Lean 4.19.0 with mathlib `c44e0c8e` and `--trust=0` reports only propositional extensionality, choice and quotient soundness for the two counting lemmas. The algorithmic proof is on paper. The [two-deletion control](one-hidden-deletion-along-a-long-parity-path.md#a-long-conflict-and-a-failure-with-two-deletions) has $t=0$ already and is outside this guarantee.
