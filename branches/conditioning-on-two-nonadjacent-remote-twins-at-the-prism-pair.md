# Conditioning on two nonadjacent remote twins at the prism pair

Family 947. In the [one-shore numbered prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) use the [both-absent marker](when-a-two-route-prism-marker-needs-no-completion-count.md) at an edge with unit endpoints $x,y$. Work after deleting forced zeros and merging duplicate conflicts. All unit degrees are at most six except possibly two units distant at least two from each endpoint. Discounts at most half have arbitrary degree.

**Result.** If the two exceptions have identical open neighborhoods, a classical polynomial-time algorithm draws the two named bits with total variation below $1/4$. In particular the result allows two nonadjacent twins of arbitrary degree. This complements the [adjacent twin result](pricing-two-remote-units-with-overlapping-neighborhoods-at-the-prism-pair.md#identical-outside-neighborhoods). At maximum switch overlap the earlier count comparison still used five private sites on each side in addition to twelve shared switches. Neither that comparison nor a width estimate above half gave an answer here. The result leaves the general complexity objectives open.

## Eliminate the whole group at once

[ReceivedJoin](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) and [RotationFactors](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py) reconstruct the triples, inversion, integer activity ratios, marked cell and active graph from the numbered clauses, pins, measured pairs and tap. Test the condition on the two high unit degrees there. With fewer exceptions use [the single remote reader](conditioning-on-a-remote-unit-site-of-unbounded-degree-at-the-prism-pair.md). For two independent twins keep all four occupations. The three nonempty ones impose exactly the same vacancy event. Replace them by one site $z$ of activity three. This preserves every exterior weight up to the same scalar. In the remaining graph each **contact**, meaning a unit neighbor of $z$, has at most four neighbors other than $z$.

For the odds at $x$ delete $y$, and vice versa. Use the [ordered product of conditional vacancies](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12). At a unit vertex $v$ delete $v$ and visit all noncontact children in increasing order. After each such child, delete it for subsequent calls, retaining its descendants. Stop any discounted child at $`[0,1/2]`$. Leave all contact children to the end as one group $D$.

With $z$ deleted, let $A$ be the probability all of $D$ is vacant at this step. It is another ordinary ordered product of conditional vacancies, now without the exceptional site. Let $r$ be three times the conditional probability that every remaining neighbor of $z$ is vacant given $D$ vacant, still in the graph without $z$. The group factor with $z$ restored is
```math
 G_r(A)=A\frac{1+r}{1+rA}.
```
Indeed the extra mass in both numerator and denominator is $rA$ in units of the original partition function. Consequently if $A$ is enclosed by $`[l,u]`$ and $`0\le r\le q`$, use $`[l,G_q(u)]`$. The map increases in both arguments on this range. The entire path through a child of $D$ now has $z$ absent. Thus no path in the calculation has more than one such change of odds.

Write $K$ for the number of distinct contacts. While $z$ is present, all $K$ contacts remain until forming $D$. This holds because only noncontacts are visited as individual children with $z$ still present. A contact is called fresh if only the bound of four other neighbors is known. Once one of those neighbors has been deleted, keep the stronger bound of three, even on a later sibling path. The term spent records this degree bound. The same vertex is still present.

After removing $D$, a fresh contact contributes at most $16/17$ to the remaining joint vacancy. A spent contact contributes at most $8/9$. This follows by erasing occupied neighbors and recording their subset as in the [weighted counting bound](../lean/RemotePrismException.lean), conditional on earlier vacancies. No independence is needed. Discounted neighbors can be ignored for this upper bound. The [reader](../experiments/conditioning_on_the_whole_contact_group_at_independent_prism_twins.py) scans up to ten qualifying survivors, using their actual residual degrees. Its price never exceeds the bounds used below.

## Finite certificate for repeated contacts

Use the [ordinary weighted product calculation](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md#a-rational-width-certificate), here with $Q=48$. For $`1\le i\lt Q`$ a child with odds interval $`[l,u]`$ contributes an upper bound on $`(1+u)^{i/Q}/(1+l)`$. These bounds may be enlarged to at least one. They multiply for a product of vacancies. If the resulting odds interval is $`[L,U]`$, the product at index $j$ bounds $`U/L^{j/Q}`$.

Two operations convert the latter input bounds $`C_j`$ to new ones.

1. For an ordinary parent use the smallest available bound on $(1+U)^s/(1+L)$ with $s=i/Q$. Given $t=j/Q$, maximize by setting $`L=(U/C_j)^{1/t}`$. On the enlarged domain $`U>0`$ the unique maximum occurs at
```math
 y^{1-t}(1+(1-st)y)^t=C_j(st)^t.
```
   Indeed the derivative has the sign of the right side minus the left at $U$. At this point the objective is $`(1+y)^{s-1}(1+(1-st)y)`$, increasing in $y$. Rounding $y$ up therefore suffices. Intersect with the trivial cap from $`[1/32,1]`$. All ordinary unit calls have at most five children, each of activity at most one. In this calculation the merged weight three is only present through the group operation.
2. For the group use any $`i\le j\lt Q`$. With $`\beta=1-i/j`$ obtain
```math
 \frac{G_q(U)}{L^{i/Q}}
 \le C_j^{i/j}(1+q)\frac{U^\beta}{1+qU}
 \le C_j^{i/j}(1+q)\frac{y^\beta}{1+qy},
 \qquad y=\min\left(1,\frac{\beta}{(1-\beta)q}\right).
```
   At zero exponent the last power is one. [Lean](../lean/WholePrismContacts.lean) verifies the group inequalities and the maximum by a supporting line. After raising to $j$ all checks are integer products.

The [executable certificate](../experiments/bounding_contacts_repeated_below_independent_prism_twins.py) rounds bounds up on a grid of $`2^{-31}`$. Floating calculations suggest witnesses only. Integer powers validate the proposed inequalities, including the ordinary-parent critical point, the selected group exponent and the root intercepts. An unsuccessful suggestion can lose sharpness or fail a check. It cannot certify a smaller bound by numerical cancellation.

### Sibling lists with fewer than ten contacts

At height zero the ordinary unit interval is $`[1/32,1]`$. Allow the discount alternative unless the site is known to be a unit. With $z$ absent form ordinary bounds $`R_h`$ using five factors from height $h-1$ and allowing a discount stop. For a contact in a group use three or two such factors, according as it is fresh or spent on entry to its parent. The parent has been deleted as well, losing one further incident edge. The contact is a unit and has no discount alternative.

Write $`B_h(m,s)`$ for coordinatewise caps on a list of at most $s$ ordinary child calls of height $h$ with at most $m$ fresh contacts among the $K$ contacts at the start of the list. We can label any excess spent contacts fresh to attain exactly $m$. At height zero take $s$ copies of the unit-or-discount cap. At positive height classify the first unit child by numbers $i,j$ of fresh and spent contacts among its own children, with
```math
 i\le m,\qquad j\le K-m,\qquad i+j\le5.
```
Deleting that unit turns those $i$ fresh contacts into spent ones. Use $`B_{h-1}(m-i,5-i-j)`$ for its noncontact children. For its final group use the product of $i$ fresh and $j$ spent contact bounds at height $h-1$, followed by the group operation with
```math
 q=3(16/17)^{m-i}(8/9)^{K-m-j}.
```
For an empty group use one. Multiply by the noncontact product and apply the ordinary-parent rule. For fixed $i$ take the maximum over $j$, also allowing a discount instead of this unit. A stopped discount can always be charged at $i=0$.

Multiply this first-child bound by $`B_h(m-i,s-1)`$ and maximize over $i$. This step uses the same depletion for later siblings as for descendants. The first child itself has been deleted when those siblings are visited. Thus its $i$ newly spent contacts have lost an incidence irrespective of which of the first child's descendants are retained. No further deletions from that subtree are assumed. Padding by factors of one covers missing children.

### Root lists and the large case

Suppose $a,b,c$ contacts touch only $x$, only $y$, or both. At either root all $a+b+c$ are already spent for ordinary children because both roots will be deleted. On the $x$ side use $`B_{21}(K-a-b-c,5-a-c)`$. The $a+c$ contacts in the final group lost one or both roots, leaving at most three or two other neighbors. Its cap uses
```math
 q=3(16/17)^{K-a-b-c}(8/9)^b.
```
When the group consists of a single contact with odds $`[l,u]`$ in the graph without $z$, the transformed vacancy range is exactly the reciprocal range for odds $`[l/(1+q),u]`$. Apply the ordinary-parent rule directly to its three or two inputs at height 20 with the extra factor $`(1+q)^{i/Q}`$. The crude odds lower bound $1/32$ still holds. Interchange $a,b$ for the second arm.

For $`K\ge10`$ use one bin. In every group of size $k$ there are at least $10-k$ other contacts. Charge $`3(16/17)^{10-k}`$ and allow each contact to start fresh, retaining the two-child bound for contacts common to both roots. This version does not spend contacts on siblings. It covers all sizes of the two neighborhoods.

For each root use an intercept on $`U-\kappa^2 L`$, computed as the minimum of $(1-t)y$ where $`y^{1-t}=C_j(t/\kappa^2)^t`$ and $t=j/Q$. Try common slopes $`\kappa^2`$ for $`\kappa=2.20,2.21,\ldots,2.31`$. With intercepts $`a_1,a_2`$ the [two-intercept width bound](../lean/SpacedPrismFlags.lean) for $`1/(1+R_x+R_y)`$ is
```math
 \frac{(\kappa-1)^2}{\kappa^2-1-a_1-a_2}.
```
All tested denominators are positive. The largest certified width over 336 configurations including the top bin occurs at $K=3$ with $(a,b,c)=(2,1,0)$. It is
```math
 \frac{34093450395648}{68220854548373}<.499752.
```
Dropping only the charge carried to later siblings gives a bound above .50395 in the three-contact test. This last number concerns the method. An actual probability difference requires two realizations.

The numerical reader uses directed rounding on the $`2^{-88}`$ grid. Ordinary factors and the product of factors have partial derivatives at most one in absolute value, and $`G_q`$ has derivative at most four. Since the latter appears at most once on any path, 64 grid units per visited vertex cover all propagated errors in the two endpoints, including both roundings of each of five child products and the final multiplication. At height 22 there are at most $`2(5^{23}-1)/4`$ visits. The resulting width stays below .4998. The earlier [signed coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) rounds the midpoint and pays the thermal perturbation within $`2^{-23}`$. Return a fair first bit and the second bit from this coin and the recovered inversion. Thus the joint error is below $1/4$. The receiver tries the previous certified intervals first. Fixed depth, bounded branching away from the merged vertex and at most a full adjacency scan per group give polynomial time, with large constants.

## Arithmetic and received checks

The closest previous entries were the ordered [single-site charge](conditioning-on-a-remote-unit-site-of-unbounded-degree-at-the-prism-pair.md) at `e5661509` and the [contact-by-contact twin reader](../experiments/quarter_sampling_with_two_twin_prism_exceptions.py) at `00e7dfe3`. The latter uses each contact separately and its global estimate exceeds .51008 for these twins. Its input-specific return still takes priority where it works.

The [checker](../experiments/check_quarter_draws_at_independent_prism_twins.py) compares the two boundary responses of the twelve-switch construction from `38baa897`. The absolute difference at identical neighborhoods was about .475221. One contact common to the two roots gave .487904, and one contact on a single side with the opposite arm untouched gave .489618. Each uses one vacancy price times three. These rounded diagnostics alone settle no class. For the interval code the checker also contracts exact configurations in 336 graphs covering every incidence pattern, including repeated contacts, large degrees and a 13-contact version of the top bin. Every tested interval contains the corresponding true probability.

### A missed signed input

Give each twin seven neighbors. Four are unit contacts also adjacent to $x$, and three are half sites. The other neighbor of $x$ is a private half site. The five other neighbors of $y$ are roots of fresh trees described below. In addition use a single shared list of five more half sites. Whenever a vertex takes $k$ from the list it uses the first $k$ **same names**.

* Each tree has root $`W_2`$, with two $`W_1`$ children. Each $`W_1`$ has one $`W_0`$ child. A $`W_i`$ uses $5-i$ from the list.
* Each of the four unit contacts takes two from the list and its own $`W_2`$ tree.

There are 271 cells, with the marker first. To count exactly, condition on the 32 assignments of the five listed half sites, each of weight two per absent site. For each assignment define $`d_k`$ to indicate the first $k$ absent. A $`W_0`$ starts with weights $`(1,d_5)`$ and $`W_j`$ maps its child pair $(a,b)$ to $`((a+b)^j,a^jd_{5-j})`$. At the contact use $`(a+b,ad_2)`$ from $`W_2`$. The three unlisted common half sites contribute 27 when both twins are absent and eight per nonempty twin pattern. Force the four contacts absent whenever either twin or $x$ is present. The last private half site contributes three or two according as $x$ is absent or present. Summing gives marker counts
```math
 (74{,}365{,}465{,}861{,}353,\ 249{,}907{,}567{,}515{,}615).
```

At both inversions the pendant reader refused, the first interval was $`[87/226,96/103]`$, and the old method stopped unresolved at width .50021166 after 3,945 visits. The group reader used 389 more visits, clearing the cutoff at height four with width .49691254 and error below .248457. Its full-depth width is .49640115 or less. The two computed XOR probabilities were .663043 and .336957 against ground values .770670 and .229330. These are genuine error guarantees on the pair from the interval, independent of empirical frequencies.

The measured replay starts after frame recognition with 834,176 bundles and 2,634,194 shuffled pair observations per sign. The marked pair, four contacts, twins and residual activities must all be recovered. The checker compares the recovered program, common factor and full ground ratio against the generator separately from sampling. It tests 4,096 seeded pair draws per sign. This test does not expand the larger upstream clauses.

Signed `0c2935d2` contains the integer certificate and the Lean declarations `WholePrismContacts.tilt_bounds` and `power_tilt`. Both passed at trust zero on Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, with only `propext`, `Classical.choice` and `Quot.sound`. The traversal, finite certificate and graph assumptions remain separate. Signed `29fe164e` contains the receiver and checker. Reproduce from the corresponding archives with

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/bounding_contacts_repeated_below_independent_prism_twins.py
python3 -B experiments/check_quarter_draws_at_independent_prism_twins.py
python3 -B experiments/check_quarter_draws_at_independent_prism_twins.py bundles
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/WholePrismContacts.lean
```

**Measured receipt.** The last replay from signed archive `29fe164e` exited zero on both complete measurement lists. The two taps were (1320809, 1320810) and (1318799, 1318800). The recovered programs, common factors and ratios on both lists matched the expectations above. Each test included 4,096 two-name draws and all four ordered bit outcomes occurred.
