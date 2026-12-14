# One signed SAT word per cover on the original variables

**Every marked field cover can have exactly one full physical completion, with zero new variables.** Keep every original clause. Append the following number of proper ternary clauses on existing names,

```math
 132N+101(P_3+P_5)+2L_3+4L_5 .
```

Here $N$ counts site pools, $`P_q`$ counts packets at prime $q$ and $`L_q`$ counts internal links of length $q$. The same list works for all activations, histories and marker values on the two fixed-header prints. The [earlier balancing construction](how-many-signed-words-lift-one-demand-cover.md) retains all old words under projection. Here we select one and discard competitors above that cover. The theorem preserves exactly the projected covers.

The input is the indexed [affine printer](../experiments/one_common_pair_of_checks_for_all_affine_marker_queries.py) or its [fixed-header version](../experiments/one_pair_of_signed_demand_matrices_for_every_formula_size.py). This construction grants the raw physical fibers of `090cce5f8`. The [writer](../experiments/one_physical_word_per_marked_demand_cover.py) needs just the public layout to append the clauses. It uses no target digits or witness to choose the list.

## A fixed choice at each source of multiplicity

Names three and four are forced false. Pad each unit with both, and each binary implication with name three. All remaining literals below use distinct other variables within each clause.

* In each pool take the 60 tokens wanting positive signed sites in their bank order. Force their leaves at positions one through sixty respectively. Force the opposite 60 tokens at positions 74 through 133 respectively. The bank order can be reversed in the print. All other leaves and their prefix ORs are then determined by the original clauses. The two extreme groups of sites are fixed by the implications at these leaves.
* Order the thirteen sites in positions 61 through 73 with twelve implications, later positive implies earlier positive. Positive here refers to the value of the signed site literal. At each allowed total $`60\le T\le73`$ exactly the first $T$ signed bits of the entire pool are one.
* In each length-$q$ link set the last variable to zero and impose decreasing order on the first $`q-1`$ bits by $`q-2`$ adjacent implications. The cumulative packet equation forces the link weight modulo $q$. All residues occur exactly once among the allowed strings. For residue zero, ordering alone would leave both constant strings.
* In each packet take the original rooted forest order. The graph is connected. Force color zero by one real one-hot literal on each of the 101 edges outside the tree. Leaf elimination solves every other color, and the original driver and prefix clauses fix every shifted alphabet and all auxiliaries.

For a valid marked cover the site totals are prescribed and each full field equation holds. Use the ordered sites and the resulting ordered link representatives. The cumulative cut equations make every packet total correct, so the tree solve always succeeds. In the other direction a word satisfying all additions still satisfies the original printer, hence gives a valid cover. Each of the four choices above was forced. The [counted unranker](../experiments/physical_fibers_above_a_signed_demand_cover.py) implements the resulting selection by its actual old rank, setting all graph digits to zero. This is generally a nonzero overall rank.

With the [unique affine expansion](one-affine-cover-or-four-homogeneous-covers.md), a live marker query gives exactly one complete satisfying word per original assignment agreeing with the history. A prescribed trial restricts that set. An unused unfixed marker gives two copies, one at either value. The fixed list adds no activation edits to either the one-sign or four-sign header. This concerns the physical SAT completion and the field equations underneath. No distance bound is asserted for new SAT constraints. Computing the extra list and checking the complete word take linear work in the indexed print apart from name arithmetic. Both witness directions take polynomial time including the matrix constructor. The [reversible exchange](removing-the-rank-register-from-a-balanced-demand-word.md#invert-every-choice) now applies with no free rank, exactly on basis states and their superpositions. The initial solution state still has to be produced.

## A lower bound allowing cross-clauses

Allow any extra clauses on the existing wires, even with mixed primes and token rows in one clause. Assume they select a unique extension at a particular feasible marked cover. Fix its surviving physical word. From every added clause choose one literal true there. It suffices to preserve these literals to preserve all the additions. We can therefore charge disjoint groups of selected literals even for cross-clauses.

For each token bank at least 59 distinct token rows must have selected leaves or prefix variables. Otherwise exchange two unmentioned destinations and update those rows. If the bank has an unused eligible destination even one unmentioned row could move there. Thus each pool costs 119 selections when its total is 60 or 73 and 120 in the interior. Let $I$ count interior pools.

Fix one prime $q$. Hold the sites and tokens constant. In a link with weight $h$ take $`\min(h,q-h)`$ disjoint swaps of a one with a zero. If the link is constant instead use one toggle between the two constant words. These are independent Boolean choices preserving the link residue. Let

```math
 D_q=\sum_{\text{links at }q}\max(1,\min(h,q-h)).
```

Together with all off-tree colors this gives a product of $`101P_q`$ copies of the field and $`D_q`$ Boolean coordinates. Every point extends uniquely by the tree equations to a distinct old satisfying word with this same cover. Real edge colors are affine functions on the product by leaf elimination. Each shifted color subtracts one driver, also affine since swaps and constant toggles are affine on a Boolean argument. By the [actual packet view](../experiments/shared_demand_sites_in_two_cubic_charge_graphs.py), even a quinary prefix bit is a function of just one such color. Thus one affine equation fixing the relevant color or link bit preserves any one selected literal on this side.

For the $r$ selected literals on this prime, subtract the required value in each equation and call the resulting affine functions $`\ell_i`$. Their simultaneous zeros on the product consist of the original point alone. Another zero would preserve all chosen literals on this side with every other side unchanged. Over the field the polynomial

```math
 \prod_{i=1}^{r}(1-\ell_i^{q-1})
```

is therefore a single point indicator. Reduce powers by $`X^q=X`$ on field coordinates and $`X^2=X`$ on Boolean ones. This never raises degree. The reduced representative is unique by the univariate root bound in each coordinate successively. The point indicator is the product of univariate indicators of degrees $`q-1`$ and one, with nonzero leading coefficient, so $`(q-1)r\ge(q-1)101P_q+D_q`$. The two primes use disjoint literals. Adding the token charges proves the lower bound

```math
 119N+I+101(P_3+P_5)+\left\lceil D_3/2\right\rceil+
 \left\lceil D_5/4\right\rceil .
```

In particular $`D_q\ge L_q`$ regardless of the retained word. This is a worst-case cost for adding clauses to this printer, without any circuit lower bound or claim of exact optimality across all additions.

The isolated order tests are sharp. To leave exactly one thirteen-bit pattern at each weight one must accept zero and reject twelve singleton words. A clause true at zero excludes at most one singleton since flipping any other coordinate leaves a chosen true literal intact. Similarly a length-$q$ link with one word at each residue must keep one constant word. Among its $q$ one-bit neighbors all but one must be rejected. The same argument gives $`q-1`$ clauses. These two local bounds assume the added tests see only that list and constants. Keep them separate from the cross-clause bound.

## Checks

```sh
python3 -B experiments/check_one_physical_word_per_marked_demand_cover.py
lean --trust=0 -DwarningAsError=true lean/SinglePhysicalDemandWord.lean
```

The [numbered replay](../experiments/check_one_physical_word_per_marked_demand_cover.py) covers both markers and all fourteen equal-digit pairs on two pools. The 90,387 variables and 1,338,338 original clauses admit the two opposite placements with link factors 96 and 3,600. With 1,714 new clauses the first passes and the second loses 240. Using any interior pair in the lower bound forces at least 1,659 additions. Separate valid old choices violate one new clause at a time for each of 240 token pins, every one of 1,414 cotree pins, the twelve middle boundaries of the first pool, and all six types of link edits. The cotree test rescores only the affected packet and the entire added list, with all other inputs unchanged.

At masks 251 and 223 the live answers were zero and one respectively, the latter after the prefix one, zero. Both header versions and both masks used the same 86,398 additions on 50 pools and 770 packets with 338 links per prime. The four 3,062,660-bit words passed 40,702,154 or 40,702,204 clauses each. Switching to 255 costs one original clause on each stale word. The general lower bound already forces at least 83,974 additions.

[Lean](../lean/SinglePhysicalDemandWord.lean) checks uniqueness for adjacent implications at a fixed weight, the link residue step under the strict weight bound, and the one-toggle loss implication with one chosen literal. Trust-zero replay uses at most propositional extensionality, classical choice and quotient soundness. The full printer and polynomial lower bound are mathematical.
