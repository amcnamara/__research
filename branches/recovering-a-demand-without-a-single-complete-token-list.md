# Recovering a demand without a single complete token list

**Overlapping lists can determine all the signs and both real capacities.** On the cyclic family below a covering needs a growing number of lists. From untyped numbered tables, the [earlier search](two-token-capacities-after-every-prefix-is-shuffled.md) finds zero covering components. The [new search](../experiments/signs_and_capacities_from_overlapping_token_lists.py) uses all the proper lists at once. At 103 sites this gives the interval 45 through 58 and excludes all six remaining totals of the wrong mark.

The gain concerns sparse acquisition. I grant the [unrestricted real screen and field projections](one-bounded-integer-from-the-numbered-cubic-syndrome.md), which can decide the same family. The orientation step here uses the tokens alone, even before looking at field rows. Obtaining a public address from an arbitrary formula remains open, as do both complexity-class objectives.

## Aligning the partial lists

First use the [numbered entrance](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#actual-inputs-and-two-proposals) on the written checks, prescribed syndrome, marker and budget. For each trial, take a proposed tuple of distinct diagonal representatives. Use the [different-site conflict graph](two-token-capacities-after-every-prefix-is-shuffled.md#recovering-the-signs-independently) without any input signs. For a nontrivial component $t$ let $`S_t`$ be the set of sites it meets. Keep the target test on each part, choosing a positive label implied by every member at that site. This gives a partial row $`u_{ti}`$ and the bit $`b_{ti}`$ that its selection forces on the raw label $`z_i`$. Require these indications to agree within each part. An arbitrary input can be declined.

Write $`d_i`$ for the raw bit meaning that the intended site is positive. If all placements of $t$ go to one sign, then for any $i,j$ in its row

```math
                   d_i\oplus d_j=b_{ti}\oplus b_{tj}.
```

Join the first site of each row to its others with those differences. Propagate from one site by breadth-first search, declining on a contradictory cycle. If connected, orient to $`d_1=1`$. Indeed any two valid labellings differ by a constant on each row, hence on each component of the site graph. Conversely a flip of any whole component preserves the displayed constraints. There are exactly $`2^{c-1}`$ normalized solutions on $c$ components in the consistent case. The current implementation requires $c=1$. This count concerns the row signs before using the field or any other constraints.

Verify every unit equation $`\sum_{i\in S_t}u_{ti}=1`$ by the same rational elimination as before. Check uniqueness of every chosen label and its disjointness from the sites. Give row $t$ sign $s$ when $`[b_{ti}=d_i]=s`$ throughout. At each site, verify mutual exclusions between its actual placements of the same sign, by binary paths. Put $`x_i=[z_i=d_i]`$. For sign one take the following direction on the numbered bits and constant column. For zero replace $`x_i`$ by $`1-x_i`$ and sum over the zero rows.

```math
                  x_i-\sum_{t:\ s_t=1,\ i\in S_t} u_{ti}.
```

Thus every direction contains just the incident choices, with no variables for the missing terms. Its expected square reduces to its mean by the implications and exclusions. The [rounding proof](two-real-capacities-for-one-numbered-demand.md#one-real-interval) and the same [column lemma](../lean/TokenMomentInterval.lean) give, on sign $s$ with $`k_s`$ unit rows, total error at most

```math
              \frac{2n+\sum_{t:\ s_t=s}|S_t|}{2(L+1)^2}<1
```

on $n$ sites among $L$ labels, since the selected labels are distinct. Use the verified equalities and path implications as additional sound moment constraints. The certified integer is in $`[k_1,n-k_0]`$. Check both modular equations by reducing the same signed linear expression in the two row spaces, adding the number of reversed terms to the constants. This is [signed row membership](../experiments/signed_directions_in_several_numbered_field_rows.py) at `787319d1`. Try every integer in range and decline this trial only on a checked contradiction. Inconsistent inferred roles alone never exclude a genuine solution. The graph operations and sparse rational elimination have the polynomial clock of the prior search, with a linear traversal of the final site incidence list.

## A growing family on a cycle

Let $`r\ge1`$. Take $2r+1$ pools numbered cyclically from zero. Define

```math
 a_0=15r,\quad a_j=15\ (j>0),\quad N_j=2a_j+13[j=0],
 \qquad k=\sum_j a_j=45r,\quad n=\sum_j N_j=2k+13 .
```

Each pool $j$ has $`N_j`$ sites and $`a_j`$ distinct tokens of **each** sign. Each token has exactly the sites of pools $j,j+1$ as its legal destinations. Encode the list in any private order using the ordinary disjoint prefix sums. Keep the padded implications to the site's sign and all same-site exclusions between eligible tokens of one sign. No token visits every site. At least $r+1$ lists are needed to cover the $2r+1$ pools, and adjacent lists meet. No positions, sites, signs, pool sizes or lists are given to the numbered reader.

Use the [two charge tori and free segments](an-adaptive-record-reader-can-keep-missing-the-common-integer.md#enforcing-an-interval-without-exposing-its-prefix-counts) with $`t=\lfloor a_0/4\rfloor`$ and $`h=2\lceil3(t+3)/2\rceil`$. List the root sites first in the construction. Since $`h\ge(45r+27)/4`$, all $n+2$ distinct sources fit $h^2/2$ positions and at most four root sites occur in one torus row. Keep $t+4$ free segments and the same degree allowance. The token budget is at most that of the complete constructor with this $k$, and pair exclusions among root tokens alone give $`L=\Theta(r^3)`$. The unchanged encoding admits a common permutation of diagonal labels before the scalar encoding.

Every word has $`k\le W=\sum_i x_i\le k+13`$. Each total in this interval can be attained before the modular tests by keeping all tokens local and varying the thirteen spare root values. With trial $`\beta`$ and fixed sign $`\kappa`$, conservation in both graphs requires

```math
                       W+\beta+\kappa\equiv 0\pmod {15}.
```

Therefore $`\beta=\kappa`$ and $`W=k+13\kappa`$. Both honest words exist by the local placements and a spanning tree in each torus. Reversing every demand gives $n-W$ and constants $`n+\beta+\kappa`$ instead of $`-\beta-\kappa`$. For the marker implication apply [TokenMomentInterval.common](../lean/TokenMomentInterval.lean) to the columns at both signs. Its input lists can have different lengths. This reuses [the interval lemma](../lean/ConditionedAffineCharacterGram.lean) on the shifted sum $W-k$. The marker promise and budget follow from the same regular print.

## Why recovery works on the numbered projection

Here are the changes needed for the [binary multiplicity proof](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#why-extra-binary-consequences-are-safe) and [component classification](two-token-capacities-after-every-prefix-is-shuffled.md#why-the-components-are-the-actual-tokens). The projection includes the actual three-label trials, the checked scalar layout and singleton substitution. At either trial, use provisional placements followed by the conditioned moving-charge laws in those proofs. These laws may have excess at a remote vertex. What matters here is survival of all one-, two- and three-owner observations, including after permanent implications. Fix the placements and controls before using the odd-denominator construction.

For each sign send four tokens from every pool to its successor and keep the rest local. Choose the four uniformly. In pool $j$ there are exactly $`a_j`$ arrivals of each sign, including the local ones. Place all arrivals uniformly without replacement and give any spare sites independent fair bits. Each site has fair sign. Every legal destination has positive probability at most $`1/N_j`$ for arrival pool $j$.

* Up to four distinct requested tokens can simultaneously take prescribed legal, distinct destinations. Their required incoming or local slots fit since $`a_j-4\ge11`$. Complete the transfer counts and then the site bijections. A few forbidden placements of individual tokens at other sites can be avoided by filling them first elsewhere. One or two additional unoccupied prescriptions of site signs can be realized by reserving arbitrary arrivals of those signs, then filling the remaining places. In particular the sign of a site avoided by one or two specified tokens can vary.
* Two different token lists therefore admit all pairs of distinct destinations. The off-diagonal incidence between those lists is connected, even if they overlap only partly. Distinct proper events of different tokens cannot be the same event. The high-mass events of one private prefix chain are still cuts, or complements of singleton choices, with at most five copies. The high collision record avoiding a site with both tokens identifies the pair and the site. To distinguish it from any other one, put a token required by only one avoidance at its forbidden site, or use the differing site, then complete as above. A leaf has probability below one half. In a link the mixed event of the required sign without this leaf has probability strictly below one half. The remaining high event is exactly the opposite site sign. Color, free-segment and fixed-control bounds are unchanged, in particular at most thirteen copies on the high side of any nonsite color class.
* Each site has $`a_{j-1}+a_j`$ eligible tokens per sign. The opposite-sign links and the site literal therefore give at least 31 copies on each side. Thus the same threshold of sixteen on both sides recovers precisely one representative per site. To identify tokens, two events at different sites still coexist unless they prescribe two destinations of the same token. The listed freedoms handle all token and site restrictions. Local color readings use the original two-star extension. Hence the nontrivial components are still the true tokens, now complete multipartite on just their legal destinations. The leaf targets give the unit and exclusion tests above. The site graph is connected.

This proof grants the previous color and padding analysis unchanged. It needs neither a uniform distribution over perfect injections nor a globally satisfying word at the wrong sign.

## Comparison with the existing tests

On this cycle even the full field elimination can find the direction separately. For a single prime choose a feasible total of the required residue by adjusting the root pool. Any one transposition of different site signs is still feasible. If a positive site moves from pool $i$ to pool $j$, send one positive token along each step of the clockwise path from $i$ to $j$, using a different local token at each step. The incoming counts lose one at $i$ and gain one at $j$. Send a negative token along the reverse trip around the cycle and fill each sign locally. For a swap inside a pool, no transfer is needed. The [affine field witnesses](one-bounded-integer-from-the-numbered-cubic-syndrome.md#finding-the-expression-without-being-told-it) therefore force equal coefficients in the intended coordinates. This gives a second way to orient on this family. The new sparse step simultaneously supplies the actual unit rows that certify both capacities.

The [adaptive record comparator](an-adaptive-record-reader-can-keep-missing-the-common-integer.md#responding-before-the-next-question-is-known) also carries over at depth $`t=\Omega(L^{1/3})`$. Start at the wrong bit with all tokens local, $`a_0+6`$ positive sites in pool zero and $`a_j`$ in every other pool. Keep the other pools fixed permanently. Only count **root** sites when reserving all sites on rows touched in either torus and the destinations or explicit sites in queried clauses. After $u$ graph and $v$ other queries the bound is $`4u+2v\le4t\le a_0`$. Keep every queried token at its original destination. For each prime $q$ fill the unreserved root sites to $`a_0+q-1`$ positives and assign the remaining root tokens locally. Both sign counts are at least $`a_0`$, and only untouched rows change their demands. The giant component inequality $`2(2t+6)^2\lt h^2`$ and all subsequent flow, Gram and rejection-table comparisons in the linked proof apply. This is an online lower bound for those particular tests, with a different completion allowed at each prime.

## Checks on the actual clauses and their numbered consequences

The [checker](../experiments/check_overlapping_partial_token_rows_on_both_marks.py) uses `060d84be` with the [aligner](../experiments/signs_and_capacities_from_overlapping_token_lists.py) at `d7bd4d70`. Run `python3 -Bu experiments/check_overlapping_partial_token_rows_on_both_marks.py`. The large tests use sparse necessary binary masks and the clause exclusions on the original permuted true-literal coordinates. The field comparison reuses the [literal Latin checker](one-numbered-demand-support-in-two-independent-eliminations.md) and signed row membership. These are numerical shortcuts for checking the identified expression. The growing scalar matrix was not materialized.

* **Earlier fixed controls.** From the signed archive I also reran [the thirteen-site census](../experiments/check_each_record_of_the_two_shared_charge_graphs.py) and [the two fixed sizes](../experiments/check_the_same_integer_on_two_numbered_charge_graphs.py) via its `small` routine on both wrong trials. For thirteen free sites the separate counts 2,730 and 1,430 have no common word. For fourteen they become 5,461 and 3,004 with exactly the all-ones string common. Its lift passes all 33,195 clauses, so this extra-site test deliberately loses the promise.
* **One missing destination.** On the former 43-site input, add a distinct padded forbidden leaf per token, one omitted destination per token and at most one per sign at each site. At 122,345 clauses and 886,615 labels the former receiver sees 1,260 candidates, 25,830 conflicts, thirty rows of size 42 and no covering row. Both the old signed and unsigned procedures decline. The new procedure verifies 15 through 28. Replace the same-site exclusion at zero-based index 113285 by a padding row. The incidence components survive but the column check fails and a wrong-mark assignment with weight 29 passes all the edited clauses. This control uses the true-label projection and unsigned support directly.
* **Three pools.** At $r=1$ the original instance has 25,704 variables, 229,849 proper clauses and 1,660,351 labels. The 2,724,786 shuffled binary masks give 103 indices beginning 172, 484 and 630. Of these 99 are records. The first has reversed sign at zero-based site 99. The reader uses 233,881 scopes after alias transport and checks all ninety unit rows of widths 60 or 73, with 53 reversed terms. Its range is 45 through 58. At the zero signing's wrong trial the old reader finds 12,463 candidates, 6,180 incident labels, 210,780 conflicts and no covering component even given the correct signs. The three-query transcript for each signing preserves four root sites and 19 or 39 raw bits across the two prime completions.
* **Split.** Removing both overlaps with pool zero on the smaller control at 1,237,681 labels gives 43 and 60 sites in separate components. All four raw sign choices pass these relative sign constraints. The connected reader declines without any inference about what additional field evidence can do.

| Fixed sign | Trial | Residues at 3 and 5 | Totals in 0 through 103 | In 45 through 58 |
|---:|---:|---|---|---|
| 0 | 0 | 1, 3 | 13, 28, 43, 58, 73, 88, 103 | 58 |
| 0 | 1 | 2, 4 | 14, 29, 44, 59, 74, 89 | none |
| 1 | 0 | 2, 4 | 14, 29, 44, 59, 74, 89 | none |
| 1 | 1 | 0, 0 | 0, 15, 30, 45, 60, 75, 90 | 45 |

Complete honest assignments in original orientation have weights 45 and 58 and pass all original clauses. A collision assignment at wrong weight 59 for sign zero fails just clause 140239. At wrong weight 44 for sign one the failure is 140674, also zero-based. These controls test the separate exclusion requirement.

[SignsFromOverlappingTokenLists.lean](../lean/SignsFromOverlappingTokenLists.lean), Lean 4.19 with `--trust=0 -DwarningAsError=true`, checks propagation and invariance under component flips, uniqueness given a root sign, and the two congruences on a thirteen-unit interval. The first and third printed declarations are axiom-free. The others use at most `propext` and `Quot.sound`. Acquisition from the printed observations, the rounding argument and the online comparison are mathematical proofs.
