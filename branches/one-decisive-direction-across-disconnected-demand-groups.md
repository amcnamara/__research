# One decisive direction across disconnected demand groups

**Even deleting one modular equation lets the wrong mark survive the real constraints.** In this family each prime gives $m$ disjoint group equations. Together, the two field projections leave $`2^{m-1}`$ possible full signed directions modulo a global reversal. Exactly one direction works as a single exclusion. The overlapping token rows recover it from numbered observations in polynomial time.

There is an exact test for an arbitrary collection of the projected equations, including linear combinations. At the wrong mark the collection suffices precisely when **the rows retained at each prime span the sum of all groups** in the intended orientation. This compares constraints imposed simultaneously, with their still-unknown site values common to both. It also yields a limitation on testing separate signed totals, one at a time.

## Instance and the received information

Take $`m\ge3`$ cyclic pools of sites. Pool zero has 43 sites and the others have 30. Thus $k=15m$ and $n=2k+13$. Each pool owns fifteen tokens of each sign. A token may choose one site of its prescribed sign in its own pool or the next pool. All choices must be distinct. Print the [private prefix and exclusion clauses](recovering-a-demand-without-a-single-complete-token-list.md#a-growing-family-on-a-cycle) in arbitrary private orders. Write $`W_j`$ for the number of positive sites in pool $j$, using the signs of the links in these clauses.

Keep a fixed sign $`\kappa`$ and a mark tied to bit $`\beta`$ as in the [charge construction](thirteen-shared-demands-survive-every-single-record.md). Now give **each pool its own** order-three and order-five charge tori. Each torus has side ten. Each reads the unmodified Boolean variables in its pool, plus $`\beta`$ and $`\kappa`$ only in pool zero. Each has at most 45 distinct sources, below the 50 available. Use the [module printer](../experiments/crossed_charge_graphs_with_separate_token_pools.py) at `d2f432ec` and the [assembled original input](../experiments/check_one_decisive_residue_across_separate_token_groups.py) at `c6c914d6`. Keep the pad, five free segments of length $`4(32+4\,\mathrm{bitlength}(k))`$ and the parity adjustment. There are $`L=\Theta(m)`$ diagonal labels since the pool and module sizes are bounded, and the free length accommodates the even degree of the field used for the scalar code.

As a control, independently for each nonroot pool one may reverse every site in **the token links alone**. All field clauses and names stay literally fixed. Denote these reversals by $`h_j`$ with $`h_0=0`$. In a reversed pool the raw number read by the tori is $`30-W_j`$. Hence the same zero test on the following quantities applies at each prime, with a harmless minus sign in the reversed pools.

```math
               D_j=W_j+(\beta+\kappa)[j=0].
```

A full solution has $`k\le\sum W_j\le k+13`$. At $`\beta=\kappa`$ place all tokens locally, giving fifteen positives to each ordinary pool and $`15+13\kappa`$ to pool zero. All the $`D_j`$ vanish modulo both primes. Solve every torus by a spanning tree. At $`\beta\ne\kappa`$, their sum lies strictly between $k$ and $k+15$. The marker is forced on both signings. This supplies the original reached syndrome, budget and distance promise of the [regular printer](one-bounded-integer-from-the-numbered-cubic-syndrome.md#what-the-input-determines).

## The exact two field projections

Use one copy per site among the untyped numbered observations. The [support proof](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#actual-inputs-and-two-proposals) and [cyclic acquisition](recovering-a-demand-without-a-single-complete-token-list.md#why-recovery-works-on-the-numbered-projection) still apply. Send four tokens of each sign out of every pool. Each site has thirty eligible tokens of a given sign, and each polarity has at least 31 positive representatives. Overlap gives one connected site graph even though the charge groups are separate. The old arguments allowing one- and two-owner readings apply within each torus or independently on different tori. A reversal changes only the name of a sign at that site.

In the unmodified literal coordinates, the affine projection at each prime consists **exactly** of its $m$ raw group equations. The field rows derived by [partition and conservation](one-bounded-integer-from-the-numbered-cubic-syndrome.md#one-field-calculation-at-a-time) give containment. For the reverse claim fix the prime $q$. Take fifteen positive sites per ordinary pool, and $15+d$ at the root where $`0\le d\lt q`$ makes its equation true. All placements may be local. Swap any positive with any negative within one pool. The token lists still admit local injections. Solve all the $q$ tori. Use a moving defect in each other torus as necessary. The denominators there are powers of the other prime, so the [field witnesses](one-signed-count-among-crossed-modular-relations.md#exact-projected-ranks-including-the-extra-binary-tests) give the degree-four moments. In this case every token is placed genuinely.

The differences of the resulting projected vectors span all zero-sum directions inside each group, by connectivity of the bipartite graph between its two nonempty signs. This proves equality, including after the extra binary trials. For a representative that is a record copy or an opposite literal, just apply its affine substitution, which holds throughout those trials. In particular the equal-or-opposite column classes at both primes are **the same disjoint groups**. The [column propagation algorithm](../experiments/signed_directions_in_several_numbered_field_rows.py) at `787319d1` declines. For a common equation with coefficients in $`0,\pm1`$, its coefficients in the intended coordinates must be constant in each group. There are $`2^{m-1}`$ normalized full signed choices and arbitrary subcollections of whole groups are possible.

## Which residuals are possible?

Fix the wrong mark. Forget the field equations temporarily and retain every destination, prefix, link, exclusion and site constraint. Then

```math
 \mathop{\mathrm{image}}\nolimits(D\bmod 15)
      = (\mathbb Z/15)^m\setminus\ker(\mathbf 1^\mathsf T).
```

Necessity follows from the two capacities. For sufficiency choose representatives in 0 through 14. Put $`s=(\sum v_j\bmod 15)-1`$, so $`0\le s\le13`$. Starting with $`f_{-1}=0`$, solve clockwise

```math
       f_j = \bigl(f_{j-1}+(s+1)[j=0]-v_j\bigr)\bmod15.
```

We get $`f_{m-1}=0`$, closing the cycle. Send $`f_j`$ positive and $`15-f_j`$ negative tokens from pool $j$ to its successor. Keep the others local. Pool $j$ receives $`15-f_j+f_{j-1}`$ positives and $`15+f_j-f_{j-1}`$ negatives, exactly thirty tokens. Use $s$ of the thirteen spare root sites as positive. These nonnegative counts fit in the actual pools. Arbitrary bijections to their designated places and the deterministic prefixes give all the Boolean token values. The resulting $D$ has exactly the requested residues.

The [Lean certificate](../lean/ResiduesAroundTokenCycle.lean) checks the two arrival counts and the cyclic difference recurrence. Its initial input $s+1$ combines the positive spare places and the wrong mark. The terminal outgoing value is zero. `Routing.send` carries a bound at every step. `exactly` proves existence of such a route if and only if the total is nonzero modulo fifteen.

### Keeping the real constraints

Each displayed token placement also supplies an exact feasible point for the [real screen](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md) on the true layout, with **all of those Boolean site totals fixed**. Hold every control, token, prefix and free bit fixed. Solve any balanced graph by a tree. For each unbalanced graph use its local uniform law with the defect in the component larger than half the graph away from the queried owners, taking products over the separate tori. Side ten suffices because $`2\cdot6^2<10^2`$. This handles up to three fixed owners and three further owners in a binary trial. Reducing odd denominators modulo two preserves every table pattern used by the law. As before, permanently inferred values agree on its support.

For the [real moment matrix](thirteen-shared-demands-survive-every-single-record.md#the-real-matrix-after-a-pin), give each torus its own orthogonal covariance coordinates and share the mean axis. Cross-torus pairs factor as the controls are fixed. A site representative, including a link copy, has its assigned value with probability one. Its linear combinations can be fixed to their actual values. The matrix is positive semidefinite before rounding, and all the same real and token test equations hold. This is a local witness for those tests. It does not satisfy a discarded field congruence with nonzero residual.

## Sharp criterion for collections of rows

Let $`A_3,A_5`$ be the coefficient subspaces on the groups for the retained linear tests on $D$, expressed in the intended orientation. For a single between-prime comparison these may each be just one row span. Always retain all the real constraints just described. The row tests impose $`a\cdot D=0`$ in their respective fields.

If both subspaces contain $`\mathbf1`$, their two sums force a multiple of fifteen, contradicting capacity. Conversely, suppose $`\mathbf1`$ is absent from $`A_q`$. Then a vector orthogonal to $`A_q`$ has nonzero sum, by ordinary linear duality. Set all residuals at the other prime to zero. The coordinatewise Chinese remainder lift has nonzero sum modulo fifteen, so the route realizes it. Every retained row is satisfied with a **single** placement and real completion.

This proves the criterion. Even the omission of a single group equation at one prime suffices for survival when all the other original equations are retained. With three groups, counts $(14,16,15)$ omit the middle pair. Counts $(14,20,15)$ omit only its order-three equation and $(14,18,15)$ only its order-five equation. Each of these settings is attainable.

For one integer expression on the site tuple whose affine equation follows at both primes, its integer coefficients are constant **modulo fifteen** on each group in intended coordinates. The single-row criterion requires those constants to be the same unit modulo fifteen across all groups. Otherwise the construction gives a placement and real matrix with the genuine value of that very expression at the two required residues. Allowing repeated site terms cannot avoid this necessity. It does not guarantee that every weighted expression passing the necessary test succeeds. The ordinary total does succeed. Among $`0,\pm1`$ coefficients, only that total and its negative suffice.


## What a search learns from one query

First suppose one keeps just the projected groups on fixed raw literal representatives and a Boolean answer per proposed full signed row. The answer says whether some permitted integer survived. The mark is wrong and the link flips are hidden. Keep the same names and use the literal representatives before any selection by multiplicity. All $`2^{m-1}`$ hidden vectors give exactly the same group projections. At the wrong mark each possible full query fails on exactly one vector, by the row criterion. On every other vector the real witness supplies an integer that passes. The schedule along the path of passing answers inspects at most $B$ possibilities in $B$ queries. For a uniform hidden vector and independent coins the chance of actually obtaining an exclusion is at most $`B/2^{m-1}`$, by fixing the coins first. Even a repeated-term query capable of exclusion must identify the same phases modulo fifteen. This comparison deliberately discards intermediate results. It gives no lower bound on a program that reads the other numbered rows.

### The actual integer loop gives more information

For a full signed query let $`b_j`$ indicate reversal relative to the signs in the token links. Let $`\ell`$ be the number of cyclic neighboring pairs where $`b_j`$ differs. Write $Y$ for the number of sites selected in the queried orientation. On the true layout, at the wrong mark, the exact integers passing the original [rounded Gram screen](../experiments/global_moment_test_for_a_prescribed_cubic_syndrome.py) before the two modular tests are

```math
                        k-15\ell\ \le Y \le\ k+13+15\ell.
```

To see necessity, each unchanged link between pools contributes fifteen positive and fifteen negative tokens relative to the common orientation. Keep just these tokens. At each site form the [column difference](two-real-capacities-for-one-numbered-demand.md#one-real-interval) of its selected literal and all kept incident hits of its sign. The same construction works for the opposite sign. Use the original site literals for this calculation. Their means and those of the chosen representatives are related by exact equalities or complements from the pair tables. Every kept choice implies its site sign, hits of the same sign at one site exclude each other, and each kept prefix row sums to one. These are direct identities of the original one-, two- and three-bit tables after permanent pad fixing. No extra path constraint need be inserted into the Gram calculation.

Consequently the sum of the squared forms on each side is its count less $`15(m-\ell)`$. Each column vector has squared Euclidean length at most $32$ from at most thirty incident choices and the two entries for a complemented site. The test accepts only an affine solution with diagonal slack $1/(2(L+1)^2)$, so the loss per side is at most $`32n/(2(L+1)^2)<1`$. The target counts $Y$ and $n-Y$ are integers.

For sufficiency independently choose $`f_j`$ in 0 through 15 and use the same balanced traffic as in the route, now allowing nonzero return flow. On a pair with equal orientations its tokens contribute fifteen. On a differing pair they contribute $`2f_j`$ or $`30-2f_j`$. With the thirteen free choices at the root these contributions cover every integer in the interval. The real witnesses above pass the original test at each such count regardless of the omitted charge balances.

Both signs of an ordinary block contribute zero modulo fifteen to a field query. At the root, complementing exchanges $-1$ with $43+1$, also $-1$ modulo fifteen. Thus the [unchanged loop](../experiments/shared_integer_from_numbered_cubic_tables.py) in `settle` tries $`14,29,\ldots,30m-1`$. Exactly $`2\ell`$ integers survive. If $`\ell=0`$ the query excludes the mark. Otherwise its **first** success has zero-based index $`m-\ell`$. The loop records one dictionary entry for every attempt up to and including that success. Counting those keys suffices. It never has to evaluate the remainder of the list.

### Recovering the signs from that trace

The [second reader](../experiments/orient_disconnected_fields_by_the_first_surviving_gram_total.py) partitions equal or opposite nonzero order-three columns, using the first column in each part for its tentative sign. It verifies each proposed full row at both primes. Denote by $`\ell(S)`$ the statistic obtained by reversing the parts indexed by $S$. Stop on an exclusion. Otherwise query the baseline, all individual reversals and all distinct pairs. The second difference

```math
  \ell(\varnothing)-\ell(i)-\ell(j)+\ell(i,j)
```

is zero at a nonedge of the hidden cycle. At an edge it is $-2$ when the two baseline signs agree relative to the hidden orientation and $2$ when they differ. All other edge terms cancel. The connected graph now determines every relative phase. Test the resulting full direction. On this family the wrong mark is thereby excluded within $`2+m+\binom m2`$ queries with at most $2m$ integer screens each.

Both this implementation and the [direct reader](../experiments/one_residue_direction_from_disconnected_groups_of_sites.py) try the previously checked layouts and supports. The direct method uses the signs and interval from the overlapping token rows and tests the proposed sum in both field spaces. It does not perform the repeated Gram calculations. For either method a malformed proposal may be abandoned. A graph inferred by finite differences cannot itself discard a trial. Every exclusion must pass the original binary, field or real checks, so the honest observation survives even outside the family. The algorithms have polynomial clocks in the written length, with large degrees in the general matrix routines.

## Signed checks and limits

The [main check](../experiments/check_one_decisive_residue_across_separate_token_groups.py) at `c6c914d6` uses the reader at `9626c392`. For three groups the source has 24,464 variables, 221,721 clauses and 1,600,975 diagonal labels. The shuffled projection uses 2,587,290 untyped pair observations and 225,897 sparse table scopes. Each of the 103 representatives is a record. There are 55 reversals. The first three labels are 581, 639, 934. The reader recovered all ninety token rows of lengths 60 or 73, and one orientation. Each prime returned three separate rows. The earlier field-only sign propagation declined all four times.

| Fixed sign | Mark | Residues mod 3 and 5 | Field candidates | Within 45 through 58 |
|---|---|---|---|---|
| 0 | 0 | 0, 0 | 0 through 90 by 15 | 45 |
| 0 or 1 | Opposite | 2, 4 | 14 through 89 by 15 | None |
| 1 | 1 | 1, 3 | 13 through 103 by 15 | 58 |

Both honest words passed every clause. At the opposite mark, the six individual omissions have full words missing only one clause apiece, at zero-based positions 1676, 14027, 35504, 47328, 68824 and 80648. Erasing just collision 132110 or 132545 admits a wrong word on the corresponding side. At five groups with two pools reversed, full-word scoring repeated these tests on 358,281 clauses. The four link orientations at three groups were also read with fixed literal names and the small projected equations supplied. Severing the root links into a private pool left components of sizes 43 and 60 and the overlap reader declined.

* All 3,150 attainable residual triples passed 377,908,650 individual token clause tests. Of all $`28\cdot64=1792`$ pairs of linear subspaces, 48 exclude the wrong mark and 1,744 have a witness. Of the $15^3$ single coefficient triples, just eight exclude it, precisely the constant units.
* The [trace check](../experiments/check_the_first_surviving_total_of_a_disconnected_gram_query.py) at `a9759cdf` runs `settle` on fifteen fixed labels. It logs a linear rejection at 0 and a first-step Gram acceptance at 15. Separately, at 3, 5, 6, 7 and 8 groups, it exhausts the flow supports by integer bit sets, then replays the proved attempted-total keys using independently permuted field rows and representatives. At eight groups all 128 hidden vectors were recovered, with 91 reaching the second-difference reconstruction and at most 38 calls. These larger tests use the exact support calculation, without running the dense Gram solver.
* The original written-matrix entrance passed all eight small controls on 1,130,296 rows at budget 141,287. The binary stage already decided them. The large examples use the sparse numbered projection and literal scoring. No full matrix of the growing family was built.
* Lean 4.19 at `9626c392` checked the five displayed routing declarations with `--trust=0 -DwarningAsError=true`. The axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. The moment constructions, integer loop and recovery theorem remain mathematical proofs.

The separate modular rows now need a **joint** direction on this family, with two ways of finding it. A general method for arbitrary projected constraints or for the unrestricted conditional computation remains open.
