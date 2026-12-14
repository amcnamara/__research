# Two real capacities for one numbered demand

**The same numbered sum lies between $k$ and $n-k$ for every placement of the tokens.** One real moment matrix certifies both ends. At $k=15$ the interval removes both surviving wrong-sign counts 14 and 29. Erasing one exclusion can move either endpoint by a full unit. Both failures have original Boolean witnesses.

## What the reader knows

Start at the [verified cubic projection](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#a-testable-projection-from-the-written-checks) of the written matrix, prescribed syndrome, marker and weight budget. At the trial marker each short word gives an assignment to $L$ numbered diagonal bits satisfying the tables on up to three coordinates. Grant that projection and a candidate from [the two field eliminations](../experiments/shared_integer_from_numbered_cubic_tables.py). This note handles the range step. It requires no charge graph, token placement or short physical lift.

The candidate lists distinct zero-based indices $i$ and signs $`d_i`$ denoting the literals $`x_i=[a_i=d_i]`$. The [interface](../experiments/two_real_capacities_on_numbered_token_rows.py) asks the two field spaces for relations on the **same indices**, verifies agreement of the normalized signs and tests the counts satisfying both offsets against the certified interval. Both spaces must come from the same trial tables. Failure to acquire or verify a candidate is inconclusive.

For the [growing inputs](an-adaptive-record-reader-can-keep-missing-the-common-integer.md) take $n=2k+13$ for a positive multiple $k$ of fifteen. In the original numbering the positive site labels are $`11,13,\ldots,2n+9`$. Label $2i-1$ means old variable $i$ is true. A change of representative must preserve the oriented literal, or complement all sites and transform the count too.

## Check the local identities

Intersect constraints on equal scopes, propagate constants, substitute them and restrict triples by their smaller tables using the [existing reduction](../experiments/modular_transport_from_three_diagonal_bits.py). An unknown scope is free. The intended projection excludes every trial violating an original clause once its variables are fixed. A padded binary clause gives the pair condition once the padding bit is fixed. Use the pointwise affine moment equations of the resulting tables, including fixed equations. Further restrictions only strengthen them.

For each sign $s$ find $k$ lists of $n$ indicators $`t_{sji}`$. Each has $n-2$ prefix labels. All indicator and prefix labels are distinct and disjoint from the sites. Verify the following on every allowed local setting.

1. Start with the first indicator. Adding each successive indicator except the last gives the next prefix. The final prefix plus the last indicator equals one. These integer equalities on at most three variables telescope to unit mass per token.
2. An indicator equal to one forces its site to have $`x_i=s`$.
3. Two different tokens of one sign cannot both choose the same site.

For the ordered printer try each first label in the supplied tables. The indicators, then the prefixes, proceed by steps of two. Token starts have stride $4n-4$. Try both orders of the signs. The true start works by the [signed rows](../experiments/two_injections_for_growing_cubic_charge_demands.py). Every passing layout suffices by the argument below. The support size determines $k$ here. There are at most $L$ starts and each trial costs $O(nk^2+nk)$ constant-size lookups after propagation. The verifier can also check proposed chains in arbitrary order.

## One real interval

Use $`*`$ for the constant coordinate. Write $`G_{**}=1`$ and $`p_i=G_{ii}=G_{*i}`$ in the symmetric matrix of [the affine moment screen](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#from-local-tables-to-one-global-matrix). Write $`p(x_i)`$ for $`p_i`$ or $`1-p_i`$ as indicated and put $`M=\sum_i p(x_i)`$. Define $`h_{si}=e_i`$ if $`d_i=s`$ and $`h_{si}=e_*-e_i`$ otherwise. Its Boolean value says that the site has sign $s$. Take

```math
 v_{si}=h_{si}-\sum_{j=1}^k e_{t_{sji}}.
```

The quadratic form of $`h_{si}`$ is the site mass for sign $s$. For a token indicator $t$ in that column, $`h_{si}^{\top}G e_t=p_t`$ by implication. Products between different tokens in that column vanish by exclusion. These identities hold on the real affine hull of the tested tables. Hence every matrix satisfying the affine equations obeys both identities

```math
 \sum_i v_{1i}^{\top}Gv_{1i}=M-k,\qquad
 \sum_i v_{0i}^{\top}Gv_{0i}=n-M-k.
```

An assignment supplies a positive semidefinite rank-one matrix. Even allowing $`G+\gamma I`$ positive semidefinite with $`\gamma=1/(2(L+1)^2)`$, each right side is at least $`-\gamma\sum_i\lVert v_{si}\rVert^2`$. Each squared length is $k+1$ or $k+2$. The total error per side is at most $`n(k+2)\gamma<1`$, since the distinct labels fit in $L$ (at zero tokens the Boolean bound is automatic). Thus every **integer** trial $M$ satisfies $`k\le M\le n-k`$. Individual marginals can be fractional.

There is an alternative polynomial implementation when the chains are unlocated. For each integer $w$ surviving the field tests add $M=w$ to [the rounded rational screen](../experiments/global_moment_test_for_a_prescribed_cubic_syndrome.py) at the same pin. The inequalities force rejection outside the interval even if the algorithm never identifies the token indices, provided the tables entail the moment identities above. Each feasible word at that count still supplies its own matrix. The extra equation has polynomial bit length, preserving the original projection and rounding bounds over at most $n+1$ calls. A dense exploratory call with six Boolean coordinates was interrupted after about 46 seconds without a verdict. The sparse certificate avoids this iteration.

For the intended family the shared field sum is $`b+\kappa+M`$, where $b$ is the trial mark and $`\kappa`$ the fixed demand. Subtract $k$ from $M$ and adjust the divisibility witnesses by $k/3$ and $k/5$. [The original interval lemma](../lean/ConditionedAffineCharacterGram.lean) at width thirteen gives $`b=\kappa`$. This requires a common integer. Unrelated totals for the two primes would leave the implication without its premise.

## Checks

[The checker](../experiments/check_the_real_capacity_interval_on_both_token_injections.py) at `455ce967` uses the necessary signed-clause tables on the true diagonal numbering, the candidate support, $k$ and $L$. It tests witnesses on the original clauses. The very large regular matrix is not materialized.

| Tokens per sign | Signed clauses | Labels | First token | Interval | Error numerators over $2(L+1)^2$ |
|---|---:|---:|---:|---|---|
| 15 | 122,315 | 886,405 | 25,161 | 15 through 28 | 688 and 731 |
| 30 | 378,649 | 2,733,607 | 65,785 | 30 through 43 | 2,263 and 2,336 |

Both fixed signs at 15 and sign zero at 30 gave the same bounds on either trial. Complementing every literal exchanges the two errors. Changing just the last sign at 15 defeats the checked certificate. For either fixed sign, replacing zero-based row 113,285 or 117,800 by duplicate padding preserves the honest assignment and permits the wrong trial with shared total 30 or 15 respectively. Each new assignment loses only the removed clause on the original. This deliberately breaks the forced-bit promise.

On mixed orientations the checker exhausts 20,000 assignments of five sites and four destinations, with the prefix names also permuted. Weights two and three have 120 witnesses each. The respective deletions admit twelve at weight four or one. Without tokens the Boolean controls reproduce 2,730 and 1,430 separately accepted length-thirteen assignments at the wrong bit, none jointly. Length fourteen admits just the all-ones choice jointly.

To separate this certificate from the token affine equations, at each endpoint choose one legal placement and rotate it through all $n$ sites. Take fourteen times the uniform law at one endpoint minus the opposite uniform law and divide by thirteen. The affine token equations survive this signed combination. In the violated direction each site has quadratic value $-1/n$, so the sum is exactly $-1$. The checker verifies every direction at both endpoints. This comparison concerns only the token equations.

[TokenMomentInterval.lean](../lean/TokenMomentInterval.lean) checks the column expansion, summation, strict rounding at a common denominator and application of the earlier lemma. Compile `ConditionedAffineCharacterGram.lean` to its `.olean` in a clean directory, then use `LEAN_PATH=. lean --trust=0 -DwarningAsError=true TokenMomentInterval.lean` there with Lean 4.19. The declarations use at most propext, Classical.choice and Quot.sound. The eigenvalue premise, acquisition and physical chart are mathematical conditions.

This prices all token choices once the test identifies a common signed support. It does not produce a reached address from a public formula or give an unrestricted complexity separation.
