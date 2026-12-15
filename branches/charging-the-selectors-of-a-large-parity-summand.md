# Charging the selectors of a large parity summand

December 15, 2026. Family 947. **A product part may touch arbitrarily many sites.** The search can pay for its distinct selector sites instead. In the comparison below, consecutive triangles overlap at every step. The rank across each cut of one decomposition stays at most two while the loss needed to use parts of bounded order grows without bound. Four selectors in the large part suffice. Width two alone does not bound the selector count.

## Decision and price

Give [the physical reader](../experiments/charging_selector_arms_in_large_parity_summands.py) the dimension, spanning rows and two bounds $k,a$. Use the [single quadratic map and its old readings](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision). On one such reading of $n$ bits assume the following.

* Each occurring scope in the maximal list $H$ has two forbidden corners agreeing just at a selector value $`x_i=b`$. Their sum as indicators over $`\mathbb F_2`$ is the product $`[x_i=b](x_u+x_v+e)`$.
* Some sublist $F$ spans the same functions and has a low word $z$ and a deletion set $B$ of size at most $k$. Every corner in $F$ agrees with $z$ at most once outside $B$.
* Each direct summand of the product list, taken as small as possible, has at most $a$ distinct selector sites. Take ranks of the full functions, including constants. There is no bound on the affine rank or on how many deletions meet one part.

Compute the summands by taking all fundamental supports in the [basis graph](finding-small-parity-parts-with-little-total-rank-loss.md#recovering-the-parts), without truncation. Call these parts blocks. The product vectors lie in a direct sum of the block spans. Any other direct partition must keep every circuit together, so no other direct partition can decrease the largest selector count.

Without $F,z,B$, return a verified physical zero or exclusion in time

```math
 (12a+2+2\lfloor\log_2(2n)\rfloor)^k\mathop{\mathrm{poly}}\nolimits(L),
```

where $L$ is input length. The logarithm can be absorbed for fixed-parameter time by $`(\ln(2n))^k\le k!(2n)`$. As in the [implication search](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md), the reader can abstain outside the promise. A successful lift is checked against the original equations. The search also works under arbitrary old pins with the budget counting only the deletions that are still free.

I used the comparison in [the partition test](finding-small-parity-parts-with-little-total-rank-loss.md#width-connectivity-and-deletion-comparisons). [Jeong, Kim and Oum, version 3, Theorem 1.1](https://arxiv.org/pdf/1711.01381v3#page=2) give a decomposition at bounded intersection dimension per cut. That bound led to testing overlapping circuits in place of a ring with a single missing dimension. Grant [Aprile and Ronco, version 1, Theorem 1](https://arxiv.org/pdf/2611.23624v1#page=4) on fundamental components and [Aspvall, Plass and Tarjan, Theorem 1](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf#page=2) on the explicit binary graph. The [old search by selectors](../experiments/charged_components_from_public_cross_dependencies.py) counts selectors together on an endpoint component. The current sum decomposition can split a single such component. The [earlier algebraic and explicit backdoor comparisons](recovering-choice-paths-after-every-parity-is-eliminated.md#why-the-usual-algebraic-comparisons-give-different-costs) still apply to the entrance. This is a witness tool. Priority remains open.

## One proposal per signed arm

Call a product hidden if both corners are in $F$. At least one corner of each scope occurs in $F$, by the cubic coefficient. In any expansion of a product through $F$, the cubic terms must cancel on every scope separately. Thus hidden products span the measured products. Directness gives this same spanning property inside each block $W$.

Propagate the pins by ordinary unit propagation on $H$. For each block form parity classes on the free sites of $W$. Join the two free targets of each product with fixed active selector, carrying the prescribed parity across the edge. Include isolates. If any class is inconsistent, exclude this branch. If a free selector would require a parity opposite to the one already imposed within a class, fix it to the disabling sign. Repeat propagation and these tests to stability. These are sound implications of the measured gates. Fixing either value of one site propagates throughout its class or refutes.

A class is passive here if it contains no free selector of $W$. An arm is one sign of one free selector. For each product on the arm, replace each target by the name of its passive class if free and in one, or by the same blank otherwise. Make these proposals for $W$.

1. Offer each free selector.
2. On each arm with an unequal pair of names, including a name and a blank, pick one such product. Offer one representative of **one** nonblank class of this pair.
3. Only on arms without such a product, look for two identical nonblank names on a product. If found, offer one representative of one such class.

This gives at most $`3a`$ sites. A block with just one selector cannot involve both its signs. The two sign subspaces have disjoint functional support. With that selector free, one target suffices besides the selector, if there is a free target at all.

## Why the proposals suffice

Call a class paid if it contains a free deletion. Assume none of the proposals in $W$ lies in a paid class. Thus paid classes are passive. We prove that all binary clauses and the requests disabling **all** three-free products in $W$ have a simultaneous model, with every forced bit at low. This is the only local completeness fact the search needs.

Keep the current pins. On free sites in unpaid classes use $z$. In each paid class take either of the two settings satisfying its parity edges, independently. Do not assume the parity edges on the other classes hold yet. A free selector triggering at low on a hidden product requires both its targets to be deleted. Otherwise one of the two forbidden corners would agree at both that selector and an undeleted target.

**Odd incidence.** Toggling an entire unpaid passive class preserves the value of every hidden product at this setting. For a fixed active selector either both free targets toggle or neither does. A lone free target would already have been fixed by propagation. For a free selector its trigger is unchanged and any active hidden product has no free target in the toggled class. Hence the toggle preserves each measured value too, by spanning. If an arm of step 2 triggered at low, the offered class would toggle exactly one target of the chosen measured product. This is impossible. Thus every product of a free arm triggering at low has equal names, possibly two blanks.

**Value.** A hidden product with fixed selector vanishes. Indeed an imposed free parity in a paid class holds by construction. If both free targets are unpaid, being wrong at low would agree with a forbidden corner at two undeleted sites. Products with all their inputs fixed are settled by propagation. For a hidden product on a free arm triggering at low, any free target is deleted and has a nonblank name. Thus there are either two fixed targets, settled already, or two free targets in the same paid class. Their required parity holds since otherwise the selector would have been disabled. Hence every hidden product vanishes. Local spanning now gives zero on every measured product, including all measured binary constraints.

**Internal incidence.** Suppose a three-free measured product triggers at low. If both targets are in unpaid classes, the parity at low holds by the preceding step. Each of the two forbidden corners agrees at the selector and one endpoint, impossible since at least one corner is in $F$. So one target belongs to a paid class. The two names must agree. Step 3 then offers a class on the same arm, possibly for a different product. It is unpaid by assumption. Both targets of that product are free and unpaid, giving the same contradiction. This proves all the disabling requests. As either setting on each paid class works, no bit there is forced. Every forced bit is at low as claimed.

The [Lean lemma](../lean/OneOfferPerParityArm.lean) `armCharge` checks the three deductions given the two span consequences, the paired and single-corner tests, and the two proposal rules when unpaid. It treats a fixed selector as a separate inactive arm with blank entries. It does not formalize the physical entrance or the whole recursion.

## Where the price enters

Use the [same retained binary graph and midpoint procedure](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md#which-paths-survive-the-hidden-presentation). The added propagation only pins logical consequences. After the pins, the hidden binary clauses together with the same requests imply the measured binary clauses inside each block, by local spanning. Hence the original path argument applies without a monomial cap. The [direct crossing test](which-shortcuts-survive-the-hidden-parity-clauses.md) also applies. The implementation keeps the saturated chain.

A local inconsistency with the requests now forces a proposal in a paid class. With conflicting requests from two blocks, either some such proposal exists at an end or the chain contains a deletion. Otherwise the end literals hold at low and hidden binary paths along the chain carry one to the negation of the other. If a proposal lies in a paid class, **both** signs fix a deletion or refute. Try each end proposal at the original pins after the midpoint tests. Two ends at two values per proposal cost at most $`12a`$ recursive children at one less budget. The midpoint alternative costs at most $`2(1+\lfloor\log_2(2n)\rfloor)`$ such children, including both signs and all the earlier retained pins. This gives the claimed bound.

## A necessary distinction between two kinds of target

The [pin checks](../experiments/check_overlapping_parity_triangles_with_one_fixed_crossing.py) include a single circuit on seven sites. For each of the two selectors $x,y$, a zero triggers equality on the first, second and fourth edges of the path

```math
 r,\ t,\ u,\ v,\ s .
```

A one triggers equality on the third edge. Each of $r,s$ at one requires $x=y$. These ten products form a circuit. Their quadratic edges form a simple cycle and the affine terms from the two poles cancel. Set the lows at $x,y$ to one, the rest to zero, and delete $u,v$. Keep both corners of each product.

Pin $y=1$. Both signs of $x$ now have three-free products, so the requests conflict. The free selectors $x,r,s$ and the first odd proposal $t$ are all undeleted. They generate no unit propagation to $u,v$ on both signs. The remaining internal proposal $u$ fixes both deletions, since $u=v$ is already required. This explains the extra case even on a consistent instance. The result concerns the specified ordering of odd proposals.

For the parity rejection test use two squares sharing $x$ only. In each square take fresh $y,u,v$. At one, $x$ requires $u,v$ unequal, $y$ requires them equal, and $u$ and $v$ each require $x=y$. Each square sums to $x$. Together they have affine rank one and form one direct summand. Pinning the first $y$ to one forces off the trigger at $x$. On both seven-site examples together all $4374$ partial assignments agreed with exhaustion. The [affine crossing example](one-remote-payment-for-each-missing-parity-product.md#an-indispensable-missing-implication) at rank seven and both signs also passed, as did a $204$-bit general affine mixture.

## A rank-two cut and unbounded total loss

Use the [private groups and controls](finding-small-parity-parts-with-little-total-rank-loss.md#one-connected-input-with-one-dimension-to-spare), retaining their $m$ private groups sharing $e,v$, the omitted corner per group, and the final signed controls. Replace the ring by a fan on $v$ and fresh $`t_1,\ldots,t_r`$. At $e=1$ require

```math
 v=t_j\quad(1\le j\le r),\qquad
 t_j=t_{j+1}\quad(1\le j\lt r).
```

Attach a square along the first spoke. A fresh $g$ at one requires $`v=t_1`$. Each of $`v,t_1`$ at one requires $e=g$. This is the four-selector variant. Without the square the fan alone is the single-trigger case.

On the monomial graph these new columns are ordinary incidence vectors. The square and each triangle sum to zero as functions. The fan and square together have $`r+3`$ monomial vertices and rank $`r+2`$. They attach at the monomial $ev$ alone and make one direct summand since successive circuits overlap in a column. The full graph has $`5m+r+39`$ vertices, one connected component and zero affine rank. In the bipartition of sites used in the original maximality check, put $g$ with $e$ and every $`t_j`$ with $v$. This preserves the absent third quadratic monomial on each scope, hence the maximality argument. The same zero lows and six deletions work. As before any explicit presentation using **all** measured clauses needs at least $m$ private deletions.

Order the three extra square edges starting at the middle of their path, then the first spoke, then for each new site its spoke followed by the edge to its predecessor. At each prefix cut at most three vertices occur on both sides. Each side has even total incidence, so its span intersects the other in dimension at most two. This gives a branch decomposition by the corresponding path with one leaf at a time, since an individual leaf contributes at most one dimension. Concatenate the other direct summands, each a circuit or singleton. Their internal cuts cost at most one.

In any partition of order at most $d$, every run of $d$ consecutive fan triangles contains a triangle with edges in different parts. Otherwise overlap forces one part to contain the run, exceeding $d$ monomials. Among the split triangles take the larger parity class of their indices. These triangles share only the center and are edge disjoint. Restricting to them gives three independent local columns per split triangle when ranks are summed across parts, and only two per triangle globally. Indeed the only cycles in this restriction are the individual triangles and their sums. Adding the remaining columns cannot decrease the excess since any increase in global rank increases a local rank too. Thus total loss is at least

```math
 \left\lceil\frac{\lfloor(r-1)/d\rfloor}{2}\right\rceil .
```

At $r=127$ the large direct summand has $130$ monomials and four selectors. The earlier order and loss bounds cannot both stay fixed as this family grows.

**Width alone.** Instead use one central product $`x(u+v)`$, and for each fresh $y$ the three products

```math
 u(x+y),\qquad y(u+v),\qquad v(x+y).
```

These are paths between $xu$ and $xv$. The same three-vertex intersection argument gives width at most two. The squares through the common edge force one direct summand with every site a selector. At $127$ paths the reader counts $130$ selectors. The zero word works even with zero deletions. This is a parameter separation. It leaves open search at bounded per-cut width alone.

## Original equations and bypasses

At $m=9$ and $r=12$ both [sparse observations](../experiments/reading_triangle_components_before_a_physical_pin.py) have $562468$ bits and $627291$ equations. The old monomial component has order $96$ and the direct summands have order up to $15$. There are $64$ direct summands, each with at most four selectors. The new rule took $310$ visits for a lifted word, checked on every row, and $2995$ visits for exclusion. No call tried more than six actual local proposals. The earlier component selector width is $14$. Its depth-four run on increasing selector frequency abstained in $1555$ visits on both signs. Reversing that order again excluded NO in five visits.

There are cheaper controls on these very files. The three designated bits give the original explanation of the verdicts. The [proof-cost investigation's two-site test](../experiments/checking_two_controls_on_the_mixed_parity_fan.py) improves that comparison on NO. Enumerate control pairs, test all four assignments by unit propagation and then binary inconsistency using only the remaining binary clauses. No single site suffices for this test. Recovered positions $5,42$ in zero-based order suffice, corresponding to original positions $61,56$. On YES ordinary zero-first greedy propagation on the recovered order fails. Trying one seed site suffices. Setting recovered bit $5$ to one lets the same greedy routine finish, and the lift passes every row. The improvement concerns a parameter guarantee on the whole promised class. It gives neither a general speed advantage nor a change to the main class objective.
