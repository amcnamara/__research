# Which public selector pivots give the first verified address

[A uniform interleaving](what-the-first-random-label-costs-on-public-prism-equations.md) can also lose the genuine selection even under polynomial restarts. The two tests consider raw label deletions and lexicographic scalar choices with two-record propagation.

On the [public two-promise SAT map](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair), compare two deterministic orders for the same normalized equations. On a connected family the order prioritizing clause records gives a real selection and a verified pair. Prioritizing individual variable indicators instead can make **every adaptive sequence** of eighteen binary contractions fail. The exact threshold is 262,144 ambiguous cells, even when each has only three possible states. Up through 262,143 cells there is an explicit successful sequence. Ordering the moments from lowest degree to highest or the reverse makes no difference in this comparison.

A general ingredient is a stronger decoding radius. Every nonzero legal order-twenty tensor with dense relative weight at most **0.49** gives a genuine selection in deterministic polynomial time. Above, the failing order produces a first address outside the reached set. This remains true after changing the half-chain support on up to $0.239 B$ coordinates. The positive family also admits a direct solution by independent local choices. The comparison prices the public elimination strategy and leaves arbitrary overlapping SAT formulas open.

## The first pivot choice

The [reader](../experiments/sparse_public_pivots_for_a_first_verified_prism_pair.py) starts with signed proper clauses. Group them by unsigned scope. A private triple can retain any of its eight states consistent with all the signs. Alternatively allow one variable shared across groups if a four-clause group has the same falsifying bit there and covers all pairs of the other two bits. Set the shared variable to its forced value and those two private bits to zero. Check every remaining group at that value, keeping all compatible states of its private pair. Refuse other overlap patterns or empty domains. No global witness, address, hidden order, or trial solution is provided.

For the connected control, use all four signed variants of $`(\neg h,a,b)`$ on the last two positions and add
```math
             (h,\neg y_i,\neg z_i),\qquad 1\le i\le n
```
on disjoint fresh pairs. The forced value is $h=0$. A cell retains $00,01,10$. In the negative control add the three remaining sign patterns of the last two positions in the first cell. This makes its domain empty.

Use the public real branch of the [guarded construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer). Fix the forced test input at the designated sign, choose zeros on its free padding and in the pigeon system, and set the split bit in each old clause to the complement of its first literal. All local records are then functions of at most one cell. The second split clause includes the split bit and both remaining literals, so its record identifies the full old triple. In particular every cell has actual labels identifying each local state. The two forced signs work in exactly the same way.

We use an explicit **restriction** of the public selector moment equations. Replace each cell by one record block on its compatible states. Use the corresponding singleton indicator or sum of indicators for every original label involving that cell. Use constants for fixed labels. Each cell table is public and has size at most eight. At degree at most $d$, keep a normalized binary table on every set of at most $d$ cells, with equal marginals under deletion. Substitution is valid including repeated cells, by multiplying indicators on that cell. Thus it gives a symmetric element of $`S_d`$ on the original labels, with all conflict zeros and equal block sums. This procedure makes additional choices of valid linear relations at the top degree. It need not give the pivot result of the unrestricted raw label equations.

Each local priority list consists of variable indicators, in variable order with value zero first, and all record indicators in lexicographic order. Choose which group of indicators comes first. On a set of cells use all products of one listed function per cell, ordered lexicographically on the function indices. Visit cell subsets in increasing or decreasing degree. Prefer value zero on each entry if consistent with all previous choices. Binary elimination with those priorities implements the rule. With total in position zero and highest-position pivots, back substitution taking every free value zero gives the same lexicographic minimum.

**Both degree orders give the product of the local answers.** For one cell, scan the list and retain the first independent basis of functions. Dependent functions are fixed by earlier ones. Expand the constant one in that basis. Normalization is the single condition that this expansion evaluates to one. The lexicographic minimum sets only its last participating basis value to one. For a fixed subset the products of the retained bases again give the first independent basis, since replacing any omitted function expands it into earlier ones. The last participating tuple in the constant expansion is exactly the product of the local last participating choices. These minima agree under deletion. Hence all of them are attained at once, even before choosing an order on subsets.

Equivalently take the odd list of states whose local record indicators evaluate to one, independently in each cell. XOR the selection powers over the product of these lists. This explains the tensor without enumerating the product. Record priority always yields the last genuine state. Variable priority in the connected control gives the three-state list since both variables individually prefer value one and the record $11$ is missing. The binary sum of the three records realizes these two preferences simultaneously.

At fixed order this uses $O(n^d)$ coordinates before elimination up to constants depending on the order. Factoring the calculation uses only one bounded elimination per cell and time $`O(n\log n)`$ for grouping. There are two local priority orders and two degree orders, with one public choice per order. No exponential enumeration is part of the constructor. Attempt at most one recovered selection per order and direction, checking every original clause. On a success encode the selection power, split half of each active chain and submit the two syndromes using the [public two-call test](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance). Its exact-support guarantee gives verified status on both, since the active fraction is at most $`649/2^{20}`$. The whole clock, including printing and verification, is polynomial at fixed order on both outcomes.

## The exact limit of linear contractions

Write $s=d-2$ and call a cell ambiguous if its odd list has more than one member. Starting from the product table just constructed, a sequence of $s$ arbitrary binary linear forms giving a rank-one matrix exists **if and only if** there are fewer than $2^s$ ambiguous cells. Hitting rank one at higher order is equivalent since one can complete the sequence by block totals.

For sufficiency, choose the last retained record in each list and assign distinct nonzero $s$-bit names to the ambiguous cells. Each form evaluates to one plus the corresponding bit in the XOR of the names of cells deviating from their chosen records. These are linear forms on the actual label indicators. Use a block-total form for the constant one. The contracted matrix sums the squares of selection vectors for which the XOR vanishes. A matrix entry tests at most two cells. At any other deviating cell the alternative records occur in even number and all have the same effect on the XOR. They cancel. On the at most two tested cells, nonzero distinct names force both to use the chosen records. Hence the matrix is the desired selection square. This construction uses the public lists and one code assignment.

Conversely fix **any** successful sequence of forms, including one chosen adaptively after reading the tensor. On a global selection its $s$ values are a constant plus the sum of the local contributions $`v_i(a)\in G=\mathbb F_2^s`$ from each chosen record $a$ of cell $i$. This uses locality of every original label. Absorb constants into a target $`\tau`$ for all evaluations to equal one. In the binary group algebra with monomials $`e_v e_u=e_{v+u}`$ write
```math
 P_i=\sum_{a\text{ on list }i}e_{v_i(a)},\qquad
 U_{ia}=P_i e_{v_i(a)},\qquad
 \lambda(z)=[e_\tau]\left(z\prod_i P_i\right).
```
Every $`P_i^2=1`$, since there are an odd number of terms, cross terms cancel and all monomials square to one. This also gives $`U_{ia}^2=1`$. By replacing the indicator in one or two cells, the total, one-cell and distinct-cell entries of the contracted matrix are respectively
```math
 \lambda(1),\qquad \lambda(U_{ia}),\qquad \lambda(U_{ia}U_{jb}).
```
Indeed multiplication by $`U_{ia}`$ replaces the $i$-th factor with just its monomial. One-cell entries use the relevant record label twice, distinct-cell entries use one label from each.

Rank one in the legal space means a genuine selection square. Thus $`\lambda(1)=1`$. In each ambiguous cell choose one retained record omitted by that square. Its element $`U_i`$ satisfies $`\lambda(U_i)=0`$. For distinct chosen cells $`\lambda(U_i U_j)=0`$. Consequently $1$ and all these $`U_i`$'s have identity Gram matrix for the pairing $`\lambda(xy)`$. They are independent in dimension $2^s$. The argument allows every linear form on the full set of labels and is independent of the ordering of the physical coordinates.

## A stronger dense threshold

Use the [stopping argument on small rank](../experiments/stopping_at_a_small_rank_on_missed_prism_chains.py) at e50de6e3 and the [greedy decoder](from-a-first-verified-public-syndrome-pair-to-an-ordinary-sat-witness.md#greedy-descent). With the tensor itself available, rank $`r\lt j`$ suffices at order $j$. There is no need to guard against collisions among several candidate scalar words.

Let $U$ be the first-axis column span of a nonzero legal $j$-tensor. By symmetry every index lies in $U$. Let $w$ be a block-total form. If it vanishes on $U$, the [repeated-form identity](from-a-first-verified-public-syndrome-pair-to-an-ordinary-sat-witness.md#an-obstruction-even-with-adaptive-contractions) makes the tensor alternating. It then has rank at least $j$. In the remaining case extend the restriction of $w$ to a basis of the dual of $U$ using $r-1$ coordinate forms. Try the $`2^{r-1}`$ choices that take each of these forms or its sum with $w$. At least one contraction is nonzero. Otherwise expand products of any subset of the $r-1$ forms with the missing positions filled by $w$, by summing over complementary choices. They all give zero. Every evaluation on basis arguments reduces to one of these contractions by replacing repeated forms with $w$, contradicting a nonzero tensor. In this step $`j\ge r+1`$ leaves at least two uncontracted slots.

In a nonzero child, an extra evaluation by a chosen form equals evaluation by $w$, and by its complement gives zero. Thus every column lies on one common line and the child is a power of a true selection. The argument applies for $r=1$ as well.

Above this stop the rank is at least $j$. The fraction of $E$ rows leaving a nonzero child is at least
```math
                 (63/64)(1-2^{-j}).
```
To see this, average the encoded weight over a uniform vector in the column span. Every nonzero vector has relative weight at least $63/128$. On an active encoded row exactly half the vectors contribute. At order one the same bound is the ordinary distance. Choosing a nonzero child of least product weight now shows that failure forces
```math
 p=\frac{|E^{\otimes20}T|}{Q^{40}}\ \ge\space
 \prod_{j=1}^{20}(63/64)(1-2^{-j})>0.21076,\qquad
 c=\frac{|C(T)|}{B}\ \ge\ \frac{63}{64}\frac{649p}{1+1298p}>0.49039 .
```
The last step is the original pairwise line-sampling estimate. This proves the stated $0.49$ recovery bound for **any** nonzero legal tensor. The implementation stops at order two on a rank-two matrix and otherwise examines at most $Q^2$ rows per level and a single closing list of size at most $`2^{18}`$. Counting all product-code weight evaluations costs polynomial time for fixed order.

On the failing connected cells the orthogonality bound forbids even a single successful path. For the proposed half-chain split on its dense support, **every** representative of the first syndrome must retain half the chain weight on each split chain. Homogeneous differences are constant on that chain by the [regular construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#paying-for-all-physical-positions). Even if $0.239B$ chain choices are changed arbitrarily before submission, the cost is at least
```math
                (0.49039-0.239)kB/2 > (1+1/3200)kB/8\ \ge\ t.
```
This rules out the first endpoint itself. Choosing a different public start can change the outcome.

## Checks on raw and reduced coordinates

The [checker](../experiments/check_sparse_public_starts_and_the_last_decodable_selector_cell.py) has four distinct comparisons.

* Before substitution, use every compatible square-free moment of degree at most three on two disjoint triples in the raw clause blocks. There are 1,178 entries including the total, with affine dimension 104. Both ascending and descending orders return the 93 active entries of a selection on two positive rows. For two negative rows the supports have 261 and 165 entries, respectively, and neither is rank one. On a direct order-two comparison with four pigeons competing for three colors or using a separate common dummy mode, both orders choose the impossible mode with 28 live entries. Deleting its selector label gives the true orientation and 16 entries. This is a small control of the public pin, separate from the large guarded construction.
* After substitution, 320 product eliminations checked both degree orders and both priorities, including the top-degree correlations. Literal binary forms on up to three ambiguous cells at $s=1$ gave three hits out of eight for one cell and zero out of 64 or 512 for two or three. The explicit construction also passed at three and seven cells for $s=2,3$. The raw reader passed the last licensed size at $s=18$, declined at 262,144, returned the record-priority word on that same source of 262,148 clauses and recognized the contradictory extension. These growing controls read the signed source. Their order-twenty physical transfer uses the proof, without materializing $`Q^{80}`$ bits.
* The stopping calculation on 764 small nonzero tensor presentations used every uniform form on the underlying bit space. It took 158 immediate rank stops, returned 482 selections including later stops, and all 282 refusals had at least the product weight claimed for that axis.
* On both [shortened three-check layouts](when-public-prism-shifts-miss-the-paired-address-verifier.md#public-shifts-and-explicit-checks) with 3,144,952 rows and cutoff 393,119, the producer receives just the public layout, decoder and shift. It evaluates the syndrome columns of the three symmetric basis matrices, checks all eight coefficient vectors and tries the two diagonal priorities once apiece. Both legal solutions are powers. The first has dense cost 1,056, the second 1,280. Choose the half split from the recovered support. Run [both archived calls](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) without the underlying word.

| Printed sign | First priority costs | Verified XOR | Second priority costs | Verified XOR |
|---:|---:|---:|---:|---:|
| 0 | 270,336 and 306,240 | 0 | 327,680 and 371,202 | 1 |
| 1 | 270,336 and 306,242 | 1 | 327,680 and 371,200 | 0 |

All eight calls verified on the first chain cut. The costs refer to the split and its explicit companion. **Both XORs occur on the same finite input.** Protection of one syndrome up to radius $t$ is consistent with this. Two normalized differences can have length up to $2t$ each. The shortened matrix lacks the full forced-input SAT promise that forbids the other sign.

[OrthogonalSelectorUnits](../lean/OrthogonalSelectorUnits.lean) proves the odd-list square in a commutative ring of characteristic two, recovery of each packed coefficient under the Gram equations, and the dimension bound given the ring cardinality. Lean 4.19.0 with Mathlib c44e0c8 passed `lean --trust=0 lean/OrthogonalSelectorUnits.lean` and the three axiom checks use only propext, Classical.choice and Quot.sound. The reduction to those equations, the sharp converse and the rank and physical estimates above are separate mathematical arguments.
