# When every selector arm can be removed separately

December 15, 2026. Family 947. **Requiring a compatible one-sign basis is NP-complete on the paired readings, even at hidden deletion budget three.** Each endpoint component needs at most one hidden deletion. Every individual arm at every mixed selector can be omitted without rank loss. Such a selector has at most two rows on one sign and one on the other. There are no affine equations in the product span. The all-zero old word solves every constructed input in its source coordinates, whether the desired basis exists or not.

At one row on each of the two signs the rank problem is polynomial by matroid intersection. More generally linear matroid parity helps when the possible omissions have the structure described below. On a signed pair missed by unit greedy, retaining both signs at two sites and actually testing their values gives the physical word and the opposite exclusion. Hardness concerns the rank demand, leaving the price of general witness search open.

## Rank and words

Use the [measured products and hidden promise](removing-components-before-guessing-hidden-parity-sites.md#what-the-receiver-can-measure) and the [ordered chart](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). For input dimension $N$ and mixed rows recover each admissible maximal list $H$ of forbidden cubic corners. On a paired reading two forbidden patterns agree at just the selector $i$, at sign $b$. Their disjoint indicator sum is $`[x_i=b](x_u+x_v+e)`$ over $`\mathbb F_2`$. Its vanishing enforces the endpoint parity on activation. All products on a common selector and sign form one arm. A selector with both arms nonempty is mixed. Denote the product span by $Q$.

At each mixed selector retain one arm, or **pay one and retain both**. Always keep each one-sided selector's arm. Require the retained products to span $Q$. Equivalently one can select a product basis paying for each selector with both signs used, then add all unused products on the retained signs. To recover the cubic span, include both indicators of each retained product and one on every other scope. Each missing mate is recovered by addition. Conversely every cubic generating sublist generates $Q$ by its complete pairs, by cancellation of the private cubic coefficient on each scope.

A hidden list with the stated promise at budget $k$ guarantees cost at most $k$. Indeed each undeleted selector fires on at most one sign among the complete hidden pairs. Otherwise a low trigger would require two deleted endpoints. This bound need not be optimal.

At cost zero set every selector to the sign opposite its retained arm. Then every retained product vanishes, so the others vanish and the assignment lifts. Unused bits are arbitrary. Minimizing the cost even for easy witnesses can therefore be a distraction.

### A polynomial boundary and the pin test

Write a matrix whose rows are a basis of the dependencies among products, with one column per product. Erasing products preserves rank exactly when their columns in this matrix are independent. Indeed, an arbitrary pattern on erased indices must be realizable by restricting a dependency. This is equivalent to expressing each erased product using the retained ones. Whole arms, including every column in them, must be erased together.

* If every individually removable arm of a mixed selector consists of one column, intersect linear independence with the partition matroid allowing at most one omission per selector. The [existing shortest exchange routine](../experiments/clause_transversals_from_signed_horn_region_queries.py) gives the maximum number of omissions.
* Grant Hamada and Iwata, [arXiv 2610.03030v2, problem definition and Theorem 1.1](https://arxiv.org/pdf/2610.03030v2#page=3), October 2026 preprint. Their deterministic algorithm over a fixed field maximizes the number of disjoint prescribed pairs whose union is independent. This handles the preceding singleton alternatives and, in the same instance, sites whose **only removable arm** has size two. For each singleton candidate make a pair with a new independent unit column shared by value across the same selector's alternatives. Give each occurrence a distinct index. Each sole two-column option is its own pair. The unit columns enforce the selector constraints exactly. Remove unusable alternatives and row reduce. If a two-column option competes with a singleton, the direct marker construction now wants a triple.
* The [implemented fallback](../experiments/compatible_selector_arms_on_hidden_cubic_maps.py) enumerates a larger omission or none at each of the $h$ selectors with at least one removable nonsingleton arm. Reject dependent selections, then solve the singleton problem in the contraction by the selected columns. There are at most $`3^h`$ such choices. The code uses ordinary matroid intersection here and needs no implementation of matroid parity.

For an optimum of positive cost $p$, the code tries all $`2^p`$ assignments to the paid selectors. It retains **all** measured equations for the [propagation and greedy completion test](removing-components-before-guessing-hidden-parity-sites.md#which-bits-need-guessing). It never assumes that a selected rank optimum reveals the true hidden deletions. A surviving trial whose greedy completion fails remains OPEN. Only a verified complete word or affine contradictions covering every assignment can give a verdict. On the legal map, `received` tries at most six readings, with supplied caps $h,p$ and total time

```math
 (3^h+2^p)\mathop{\mathrm{poly}}\nolimits(L)
```

in the input length $L$. A skipped or inconclusive reading contributes no exclusion. The cost-zero test is complete within the first cap and returns a physical word satisfying the original rows. In general, a failure of the rank objective alone never excludes a word.

### Prior comparisons

The closest existing construction here is the [Hitting Set obstruction for a Horn basis](the-hidden-horn-budget-after-merging-affine-copies.md#a-parameter-preserving-obstruction-to-finding-a-basis-first). Every selector in that example already uses just one sign. Its rank cost here is zero. Grant the [earlier cryptographic comparisons](affine-projections-pay-for-two-hidden-parity-selectors.md#comparisons-that-fix-the-decision), including ElimLin, and the [bounded-arity explicit backdoor result](charging-a-parity-split-with-a-third-pinned-selector.md#input-and-earlier-costs). These test solutions or explicit deletions, with no requirement to preserve the measured linear span after choosing signs.

There is a direct analogy with conflict-free bases. Opposite signs of a selector give a complete bipartite conflict between products. Darmann, Pferschy and Schauer, [Theorems 1 and 3](https://optimization-online.org/wp-content/uploads/2009/01/2188.pdf#page=4) and [the published comparison](https://www.sciencedirect.com/science/article/pii/S0166218X1000435X), separate disjoint conflicts from paths of length two for weighted spanning trees. Grant that distinction. Our test requires unweighted feasibility on the actually recovered products, under a small hidden budget, with a known solution even on failures. The proof below realizes the conflicts within the allowed cubic closure. I checked the linear parity result, independent transversals, negative disjunctive constraints and the related [local matroid comparison](weighted-clause-nominations-from-the-signed-horn-regions.md). Priority is open.

## A whole arm against a singleton

Start from a 3-CNF on Boolean variables. Add one common positive literal $t$ to each clause. Add the two clauses

```math
 (\neg t\lor D),\qquad(\neg t\lor\neg D).
```

They force $t=0$, so satisfiability is unchanged. Allowing both signs of $D$ to count as true would permit $t=1$ independently of the input. This is used only for the hidden generating promise.

Give each occurrence of each variable other than $D$, including $t$, its own pair of consecutive positions on an even cycle for that variable. Regard the logical value at position $h$, indexed from zero, as the physical bit plus $`h\bmod 2`$. Use the even position for a positive occurrence and the odd one for a negative occurrence. Each occurrence literal then has physical positive sign. Enforce each implication from one logical position to the next cyclically. The clauses for these implications have both signs positive or both negative, since successive positions have opposite parities. Satisfying the cycle means the logical values all agree.

Call the resulting clauses groups $j$. Each group has at least one ordinary literal. In any one group all ordinary literals have the form $`L_{ji}=x_i+s_j`$ with a common $`s_j`$, interpreted as truth values. Each ordinary position occurs on both signs in the cycle and at most once more. Thus a position has multiplicities one and one or two and one. For the final two groups involving $D$ put $`d_j=0,1`$ respectively, with distinguished literal $`G_j=D+d_j`$. Use $`d_j=0`$ in other groups, where $`G_j`$ will be a reference only.

### Realizing the quotient by physical triples

Take two shared sites $`v_0,v_1`$ and one fresh site $`u_j`$ per group. Use $`v=v_{s_j+d_j}`$ within that group. For each ordinary occurrence print the two forbidden patterns of each of the following products, combining identical links only once.

```math
 L_{ji}(u_j+v),\qquad
 u_j(L_{ji}+G_j),\qquad
 v(L_{ji}+G_j).
```

In the two groups containing $D$, also print the product $`P_j=G_j(u_j+v)`$. These are all legal products. In particular every link selected by a given $v$ with the same $i$ has the same constant, since its layer is $`s_j+d_j`$. The link selectors $`u_j,v`$ are one-sided. Here printing a product specifies a target **measured** pair. The generating subset for the public quadratic map is given below.

Modulo the subspace of link products the occurrence product equals $`P_j`$, by adding its two links. Consequently the full product span is generated by all links and **all** reference products, including the virtual ones. Those generators are independent even on their quadratic parts. The monomials $`u_jx_i`$ and $`vx_i`$ first separate every distinct link. The remaining $`u_jD`$ separate the references. In particular the affine part is zero.

In this quotient retaining arms spans precisely when every group is represented. Equivalently a detector for group $j$ sums coefficients on $`u_jD`$ and all $`u_jx_i`$. It kills the links, detects the reference for $j$ and kills every other reference. [Lean](../lean/SelectorArmsAcrossSharedLayers.lean) proves the general span equivalence from these detectors and the differences lying in the link subspace. Every mixed selector arm is separately removable because each group it covers contains a different literal as well. All ordinary groups inherited from the source have the added bypass literal, and every implication and both groups with $D$ have two different positions.

Retaining just one sign at every mixed selector amounts to a truth assignment, using the sign **retained** as that site's value. Covering the groups imposes all the implications and the two final clauses. Thus cost zero is equivalent to satisfiability of the source. For the physical word, the solver instead takes the **opposite** signs to deactivate the retained arms. These are different uses of the same data. The optimum is zero or one, since retaining both signs at $D$ suffices via the bypass.

### No other measured product

Each listed scope has one pair. Adding another corner in the cubic span would require a listed scope by its cubic coefficient. Subtract an existing indicator of this scope. The difference is in $Q$ by cancellation of the top terms. We show that $Q$ restricted to polynomials supported on that scope is just the line of its product.

Indeed, write a combination in the link and reference basis. For each private site $`u_j`$, absence from the scope forces its links and reference to have zero coefficients by $`u_jx_i`$ and then $`u_jD`$. For each shared site $v$ and position $i$, the coefficient on $`vx_i`$ comes from its sole link.

* On $`(v,D,x_i)`$ only that link remains. On $`(u_j,D,x_i)`$ there is no shared site, so the $`vD`$ coefficient also forces the one possible reference to disappear.
* On $`(u_j,v,D)`$ only that reference remains. On $`(u_j,v,x_i)`$ only the reference and the two links at this occurrence can remain. Vanishing of $`u_jD,vD`$ forces their three coefficients to agree. Their sum is the occurrence product itself.

Thus the difference can only be zero or the sum of the existing pair. The maximal list is exactly the target.

### Three hidden deletions on either outcome

The endpoint components separate $D$ together with the ordinary positions from the two layers, one component for each $`v_s`$ and its private sites. Delete $`D,v_0,v_1`$. Orient all layer and private sites low at zero. For the ordinary sites take the **complement** of the consistent cycle assignment with $t=1$ and every source bit zero.

Keep both corners of every link and both actual reference products. They obey the agreement bound. A link selected by $`u_j`$ triggers high and has $D$ deleted. A link selected by $v$ has both its selector and $D$ deleted. Both actual reference products use two deleted sites. For every occurrence true in the cycle assignment keep both corners, since it triggers high in this orientation and $v$ is deleted. For every false occurrence keep just the corner with $`u_j=1`$. Its mate has $`u_j=0`$ and is omitted.

Every group is covered by complete pairs because the two actual references are both retained. The product span is therefore unchanged. We also kept a corner on every scope, proving equality of the cubic spans. In the source coordinates the all-zero assignment already solves all products since $`u_j=v=0`$.

The [signed writer](../experiments/both_selector_signs_separately_dispensable_on_every_mixed_site.py) puts two unused sites first. Thus the first plane ambiguity in the ordered reader cannot change any listed scope. Later bit translations only interchange sign names or flip endpoint parities, preserving the rank objective. Print the stated generating subset by the [original mixed construction](../experiments/check_mixing_the_affine_information_in_a_fixed_polar_map.py). The number of sites is linear in the source length and the resulting rows have polynomial total length. This proves hardness whether given the paired list or asked for some admissible paired reading on a legal mixed input. A reading and chosen arms are checkable by the polynomial reader and row reduction. Equivalently one can include a certificate of legal mixing and of the small hidden list for the corresponding language version. This gives the asserted NP-completeness for the selection test, with no restriction on which assignments a general SAT solver may try.

For any fixed allowance $p$, use $`p+1`$ disjoint copies away from the unused plane. Costs add, since quadratic supports are disjoint and the product spans have no affine part. This makes deciding cost at most $p$ hard at hidden budget $`3(p+1)`$. It does not establish hardness of finding **some** choice within the full hidden budget on a promised instance.

## What the tests returned

The [rank controls](../experiments/both_selector_signs_separately_dispensable_on_every_mixed_site.py) include the two formulas $`(x)\land(x)`$ and $`(x)\land(\neg x)`$. The $33$-site systems have $156$ and $157$ generating corners, both with $172$ measured corners and product rank $70$. Exhaustion found two compatible complete sign choices and zero, respectively. The two choices differ at $D$. In both cases the certificate charging just $D$ passed. The checker also recomputed closure on $24,37,49$ sites. At $134$ and $151$ sites it used the constructed lists and tested both choices of $D$ on every consistent cycle assignment with $t=0$, giving one source solution and none. Only the smaller systems used explicit cubic closure.

### A public word without the rank certificate

The [direct test](../experiments/blocking_the_one_sided_arms_of_a_mixed_selector_map.py) needs neither the designated guard nor the signs, group names or source solution. In each paired reading take every selector occurring at just one sign and set it to the opposite value. Accept this partial assignment if every measured corner already disagrees with at least one fixed bit. Fill all other bits arbitrarily and lift. On any legal map this polynomial test either returns a verified word or declines.

On the reduction every ordinary position occurs with both signs in its implication cycle, as does $D$ through its two actual products. Thus the one-sided selectors are exactly the private and shared layer sites. Their forced choices in this test become zero in the source convention. This kills each link and sets both endpoints of every occurrence and every reference to zero. The property survives translations and the ambiguity of the unused initial plane. The reader therefore **always** finds a physical word on the rank-hard image, using only the received rows and dimension.

The test fixed every shifted private and shared site on $256$ shuffled lists of up to $719$ sites and $4540$ corners. It also found old word $17$ on the $804$-bit mixed control below with zero feasible one-sign choices, passing all $923$ original rows. Run `PYTHONPATH=experiments python3 -B experiments/blocking_the_one_sided_arms_of_a_mixed_selector_map.py`.

### No individually compulsory site

The [physical comparisons](../experiments/check_compatible_arms_before_lifting_the_old_word.py) use `EIGHT` from the [earlier rank check](../experiments/check_conflict_first_splits_with_one_hole_per_parity_component.py). Each integer mask denotes a single position and a row $`(i,b,u,v,e)`$ says that sign $b$ at $i$ enforces parity $e$ on $u,v$. Append

```math
 (2,1,1,8,1),\quad (1,0,32,64,0),\quad (16,1,1,8,d).
```

At $d=1$ the old solutions are $149,213$. At $d=0$ there is none. On both, $31$ generators give $32$ measured corners. The $16$ products have rank $15$. Each of the three mixed selectors has one removable singleton, at signs zero on mask $16$, one on mask $4$ and zero on mask $2$. Their three dual columns are the same nonzero point of a one-dimensional space. No two can be omitted together. Every optimum therefore retains both signs at two sites, whatever the order of the tests.

Seed $83147$ gives $543$ bits and $626$ rows. Both surviving paired readings on each verdict defeat unit greedy, and neither contains a compulsory selector. The [public solver](../experiments/compatible_selector_arms_on_hidden_cubic_maps.py) uses only dimension, rows and caps. Its recovered omitted arm has sign one on mask $2$. It pays for masks $4,16$ and tests the pins on the **full** system. It returns a physical solution reading $149$ after two cases and excludes all solutions after four cases on the other input. The recovered ElimLin test and [earlier branching](finding-the-external-component-in-a-hidden-parity-split.md) also give both answers.

### Separating the certificate from the old word

For a small control of the rank question take a single hyperedge on $q=1,2$ vertices, with two disjoint variable copies indexed by $d=0,1$. For each copy use two groups indexed by $s=0,1$, with ordinary literals $`x_i+s`$ on every vertex of that copy and an actual guard $D+d$ in each group. Use a distinct shared site per sign $s$ instead of per $s+d$. This is valid because the copies have disjoint variable names, so every shared link is still unique on its scope. Charge $D$ and the two shared sites as hidden deletions. At low vector zero every group has a complete guard. All other closure and quotient checks are as above. On a one-sign choice exactly one copy needs both colours among the selected sites. Thus the number of choices is

```math
 2^{q+1}(2^q-2).
```

At seed $83143$ the $804$-bit and $1554$-bit inputs each have two paired readings. Exhaustive arm deletion on those readings gives zero and $16$ cost-zero choices respectively. On the first the procedure pays for one site, tries one pin assignment and lifts old word $17$ through $923$ rows. On the second it deactivates a compatible spanning list directly and lifts old word $48$ through $1773$ rows. Unit greedy also finds a word in both controls. These two smaller constructions illustrate the certificate distinction. They do not impose the occurrence bound of the reduction.

Reproduce from the repository root with `PYTHONPATH=experiments python3 -B experiments/both_selector_signs_separately_dispensable_on_every_mixed_site.py` and `PYTHONPATH=experiments python3 -B experiments/check_compatible_arms_before_lifting_the_old_word.py`. The latter checks the supplied word against every original row and prints the SHA-256 digest of each serialized input. Use `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/SelectorArmsAcrossSharedLayers.lean` in the mathlib workspace. On Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, `SelectorArms.coversExactly` reports `propext`, `Classical.choice` and `Quot.sound`. The reduction, closure and complexity arguments are checked separately mathematically.
