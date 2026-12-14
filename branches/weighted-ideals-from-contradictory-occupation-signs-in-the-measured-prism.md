# Weighted ideals from contradictory occupation signs in the measured prism

[Beyond dimension two](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md), relative #BIS approximation suffices for every acquired implication order. The converse uses both surviving ground shores and a single unmeasured pair at an old endpoint.

**Result, family 947.** From a numbered homogeneous SAT prism, its frame pins and signed measurements, [the reader](../experiments/weighted_order_ideals_on_measured_prism_implications.py) can recover hard implications even when the [single occupation interpretation](recovering-required-cliques-in-the-two-name-sat-prism.md) is inconsistent. If each original shore is certified empty or admits the binary reduction and order test below, with at least one surviving ground, this is an **exact** expected polynomial-time sampler of the original measured exterior at registered repetition. In particular it samples the two unobserved names jointly. A native word can be completed for scoring. The general two-name problem and the proposed implication from P = BQP remain open.

## Recovering directions, equalities and prices

Start with the [signed indicator reduction](sampling-weighted-perfect-matchings-in-the-measured-planar-sat-prism.md) on each shore. The original three twelve-site ground words on each interior give distinct local choices. Require their measured indicators to become constants or signed individual bits after parity elimination. Retain the entire list of words at each key. After constant propagation accept only tables with at most two varying columns. Repeated and oppositely signed comparisons are allowed.

Write $`x_u`$ for a free bit. Each absent pair $(a,b)$ supplies the implications
```math
 [x_u=a]\Rightarrow[x_v=1-b],\qquad
 [x_v=b]\Rightarrow[x_u=1-a].
```
If a value reaches its own opposite, remove that value. If both do so, the shore is empty. These are the ordinary Boolean implication tests. For sufficiency of the remaining reduction it is enough that every removed value is impossible. The graph contains the contrapositive of every path. Thus, if one endpoint of an absent corner is fixed to its forbidden value, the opposite endpoint must also be fixed, since assuming its forbidden value leads through the first pin to its opposite. Restrict the actual tables, retaining all lists. This also handles a pin inferred through several tables, before any occupation choice is made.

Set $`z_u=x_u\oplus g_u`$. Solve
```math
 g_u\oplus g_v=1\oplus a\oplus b
```
for every remaining absent pair, by propagating XOR along each connected component. A contradiction is a refusal. It does not certify zero mass. Every transformed forbidden pair now has opposite bits. Forbid $(0,1)$ by putting the lower site first, $`u\le_P v`$. Reverse the arc for $(1,0)$. Two allowed keys with both columns varying supply both directions. Condense the strongly connected components and take transitive closure. The occupied components are precisely a down-set, or order ideal, since occupying an upper component requires every lower component and there are no other constraints. Expanding the components and undoing the signs recovers each original key. The alternate gauge in any connected component reverses its order and complements the selected sites, preserving all original assignments.

Pool zero-column list lengths into a scalar. Accumulate both unary list sizes at each site in $`U_u(0),U_u(1)`$, initially one. In a binary table with two keys, either coordinate determines the other, so charge the key length to the first coordinate alone. Three distinct keys have unit lists. The recovered base $C$ is the scalar times $`\prod_u U_u(g_u)`$. The activity at a condensed site $v$ is
```math
 \lambda_v=\prod_{u\in v} U_u(1-g_u)/U_u(g_u).
```
Keep the base even if the opposite shore has a different dimension. The exact ground mass is $`C\sum_{I\ {\rm ideal}}\prod_{v\in I}\lambda_v`$. Sampling uniformly from each restored key cancels its list length. Every logical ground filling is therefore drawn with equal probability within this shore.

## What the counter takes as input

We grant [Dyer and Müller, 2018 version, Theorem 5](https://arxiv.org/pdf/1808.09853v1#page=4) for the unweighted chain recurrence and [Steiner, Ars Combinatoria 47, §2, Theorem 1](https://combinatorialpress.com/article/ars/Volume%20047/volume_47_paper-18.pdf#page=4) for the weighted ideal recurrence with nonnegative integer exponents. The transfer here includes reconstruction of the order, the original list factors of either sign in the exponent, and the restoration of both named shore laws.

Find a strict transitive orientation $Q$ of the graph of incomparable pairs in $P$. Use the implication-class algorithm of [Golumbic and Trenk, §1.4.2, pp. 9–10](https://assets.cambridge.org/97805218/27584/excerpt/9780521827584_excerpt.pdf#page=9). An induced two-edge path must have both edges entering or both leaving the middle. Propagate a chosen direction through these constraints, delete the oriented class, and repeat, testing the final result for acyclicity and transitivity. A conflict or failure is outside the class. This test is equivalent to dimension at most two. Indeed, two defining extensions orient incomparable pairs by the first extension, since the second reverses all such pairs. A two-step directed path between incomparable pairs must have incomparable endpoints for the same reason. Conversely $P$ with $Q$ and $P$ with reversed $Q$ give total extensions. Neither tournament has a directed triangle, as two edges of one type would force the third in the other direction by transitivity.

Every ideal is determined by its set of maximal sites, linearly ordered by $Q$. Each $Q$-chain occurs in this way, including the empty chain. Write $D(v)$ for the principal ideal of $v$. If $`x<_Q y<_Q z`$, then
```math
 D(x)\cap D(z)\subseteq D(y).
```
Indeed a common lower site $w$ cannot be above $y$, since this gives $`y\le_P x`$. If it is incomparable to $y$, then $`w<_Q y`$ contradicts $`w\le_P z`$, and $`y<_Q w`$ contradicts $`w\le_P x`$. Thus the most recent maximum suffices for pricing the newly covered sites. With $`A(\bot)=1,\ D(\bot)=\varnothing`$ and the empty sentinel before all sites, use
```math
 A(v)=\sum_{u<_Q v\ {\rm or}\ u=\bot} A(u)
       \prod_{w\in D(v)\setminus D(u)} \lambda_w .
```
The normalized count is $`\sum_v A(v)`$, including the sentinel. Select the last site by these masses and trace predecessors with the individual summands. Take the union of the selected principal ideals. The interval fact makes the charged layers disjoint and exhaustive along every chain. Every product has polynomial bit length, since each varying original list ratio is $1,2$ or $1/2$ and there are at most exponentially many ideals in the number of bits. All values use exact dyadic rationals. The implementation takes polynomially many operations, including recognition, implication reachability, and at most cubic work for the displayed recurrence.

[WeightedPrismIdeals](../lean/WeightedPrismIdeals.lean) checks the sign equation, common lower site property and the last-site equivalence for charging an individual site under the stated order hypotheses. Lean 4.19 with `--trust=0` reported no axioms for all three statements. The entire recognition and sampling algorithm is supported by the written proof and Python tests.

Use the original [named affine lift](../experiments/named_parities_on_observed_planar_sat_fibers.py). For logical length $N$, residual rank $s$, let $`D=2^{N-s}`$, $R=2N+31$, $q=(524643/134217728)^R$. All compatible words have equally many lifts. Race the **sum** of the exact shore totals against $Dq$. On the ground arm choose a shore in proportion to its exact total. On the other arm choose a uniform compatible logical word of gap $d$. Accept with probability $`q^{d-1}`$ if $`d>0`$, otherwise reject. Restart on rejection. The unnormalized accepted masses are one per ground and $q^d$ per higher word. The mean attempts are at most $1+Dq$. The final uniform lift preserves the law, and the thermal difference from ground conditioning is at most $Dq$. All counts, powers and sampler thresholds have polynomial bit length. The expected-time qualification allows uniform integer draws from fair bits.

## The pressure of sites below the maxima

Use [the original signed port layout](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py). For a comparison $`u\lt v`$, present the two literals $`(z_v,1-z_u)`$ to one service. Its private third option fills the case with both literals zero. All three legal pairs have one filling, and the missing pair enforces the implication. Alternate the source phases on each even chain to give a common weight $`2^{h/2}`$ at length $h$. A copy of the first state indicator at an otherwise unconstrained edge has list length one on bit one and two on bit zero. Aligning $b$ extra such sites gives activity $2^b$ or $`2^{-b}`$, with empty multiplicity one or $2^b$, by reversing the first link only. The propagated copies use the two separate occurrences of that state indicator. At the physical level one changed sign is one pair measurement. An unused socket on the observed source supplies a probe. The [two-name compiler](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py) fixes the calibrated XORs of 14 pairs in its bundle so the final two unmeasured names read that bit by XOR.

* **Diamond.** Use the four covers of the two-by-two grid. Give the minimum activity $t=1/8$ or $8$ using three extra sites. There are five nonempty ideals, all containing the minimum. The correct count divided by the base is $1+5t$. Pricing just the maximal antichain gives $5+t$, since the minimum is maximal only in the singleton ideal. Even adding downward closure after such a draw would give probe probability $(4+t)/(5+t)$ instead of $5t/(1+5t)$. The base is $3^3 2^4$ times the empty multiplicity. The old signed monomer and general two-use readers both count this example correctly despite the failure of the single occupation sign test.
* **Complete chain.** Use all six comparisons on four sites in chain order. Give the minimum activity $1/4$ by aligning its two sources, and the second site $t=1/2$ or $2$ using one extra indicator. The base is $3^3 2^5$ times that last empty multiplicity. The four nonempty prefixes cost $(1+3t)/4$ together. Each variable has three uses. The signed conflict graph on individual literals has no triangle and needs three distinct resources per variable. The monomer and two-use tests both decline. Private elimination cannot start and the forced forbidden corners at the middle sites disagree for [the scaling reader](scaling-conflicting-ports-in-the-numbered-prism.md). The order here also admits the elementary prefix count. Three-state elimination ties on both small tests.

The [numbered checks](../experiments/check_weighted_order_ideals_on_measured_prism_implications.py) change exactly one measurement value, preserving all addresses within each comparison. The initial two joins lock the active shore. Independently fixing both names in all four ways gives joint ground probabilities $((1-p)/2,p/2,p/2,(1-p)/2)$ for $00,01,10,11$. The recovered XOR probabilities $p$ and complete costs are as follows, lower activity first.

| Layout and order | Unmeasured names | Ground counts | XOR probabilities | Repeated verifier losses |
| --- | --- | --- | --- | --- |
| Bare diamond | 467201, 472323 | 5616, 17712 | 5/13, 40/41 | 1092378, 1120624 |
| Decorated diamond | 519246, 604933 | 5616, 17712 | 5/13, 40/41 | 1129374, 1146906 |
| Bare chain | 462240, 462651 | 2808, 2376 | 5/13, 7/11 | 1106014, 1107962 |
| Decorated chain | 556888, 590564 | 2808, 2376 | 5/13, 7/11 | 1110381, 1144471 |

The diamond has 524 measured pairs, $`2^{211}`$ compatible logical words and $`2^{6105}`$ lifts per word. The chain has 584, $`2^{209}`$ and $`2^{6047}`$. Both use $`N=228,\ R=487`$, so the thermal corrections are below $`2^{-3198}`$. The signed parser read the unit-repeat file with registered weight. The verifier test scored the complete duplicated names in 221906700 bare or 291982500 decorated clauses, at $P=389310$ and strict cutoff $1094934.375$. Only one of the eight ordinary draws passes. The result guarantees the sampling law.

For a separate two-shore control, remove the two locks and omit the extra bias links on the diamond. Align both occurrences at each source so on the opposite shore the site bits are automatically $1,1,0,0$ in row order. Each active service literal equal to one for this pattern gets the first-state socket. Every zero gets a separate other socket. This leaves all $`3^{18}`$ fillings on the opposite shore. The active shore has base $3^6 2^4=11664$, activities $1/4,1/4,4,4$ and total $41553$. Its smaller relative mass is $19/177166$. The minimum bit is one throughout the automatic shore and is absent only in the empty ideal on the active one. The exact ground XOR probability $265741/265749$ was independently reproduced on both printers.

## Growing signed comparisons

**Grid.** Use all cover arcs of the $r$-by-$`r`$ product order. Permute names, literal gauges, arc order and socket order. Price the antidiagonal alternately at $4,1/4$, and attach $5r$ extra copies to the minimum. Keep its physical probe fixed. Without this extra bias, write $A$ for the sum of products over nonempty ideals. The singleton minimum costs one and there are $`\binom{2r}r`$ ideals by their decreasing row lengths. Thus $`1\le A<2^{4r}`$. The measured switch gives probe probabilities
```math
  A/(2^{5r}+A)<2^{-r},\qquad
  2^{5r}A/(1+2^{5r}A)>1-2^{-r}.
```
Independent row-length counts and recomputations with the actual probe fixed agree at sides 2, 3, 4, 5, 8 and 12. At side 12, $A=30131305881/4096$ with 734 logical joins. Both published whole-edge orders have width 144 at budget 13. The analytic bound on the physical law adds at most $Dq$ on each print.

Incoming and outgoing comparisons forbid opposite values of an interior site. Hence the earlier occupation rule fails before either module contraction or triangular root recovery. In the signed conflict graph on literals, each missing pair forms its own resource because positive and negative roles are separated. An interior site needs four uses. The degree-two private reductions remove only the four corners for $`r\ge4`$, joining each corner's two nonadjacent neighbors and leaving all other degrees at least three. The private and scaled pair readers still face plain three-entry tables and incompatible forbidden values. The original three-state elimination sees the grid as a minor by contracting each private source chain and one link of each service, so it has unbounded width. For a direct lower bound, all row-column crosses are connected and meet each other. Their subtrees in any tree decomposition have a common bag. Meeting every cross costs at least $r$ sites.

The grid admits a cheap direct recurrence **given the geometry**. In particular, a large linear span alone does not show that many genuinely completable partial assignments must be stored. The next control tests this distinction.

**Layers.** At each of $r$ levels, put $r$ sites with indices $`0,\ldots,r-1`$. Require the site $j$ at level $a+1$ to imply each site $`i\le j`$ at level $a$. This is exactly coordinate order on $(i,(r+1)a-i)$, after transitive closure. Use independent signs and activities in $`\{1/4,4\}`$, with permuted names and shuffled rows. Given the levels, condition on the length $m$ of the all-one prefix on the previous level. The next level may use only positions below $m$. To have new prefix length $`k\le m`$, take the first $k$, skip position $k$ when $`k\lt m`$, and freely sum positions between $k$ and $m$. This independent comparator matches the acquired full weight.

In **every** ordering of whole edge interiors some cut has at least $`2^{\lfloor r/2\rfloor-1}`$ distinct partial syndromes that actually extend to solutions. Use the [source tree columns](all-matching-sizes-from-shared-ports-on-the-measured-sat-prism.md). Each source chain with one leaf per incident binary service has independent row coordinates. The only dependence among its incidence columns is their full sum. The three legal keys at a service span both independent leaf directions. Thus a partially read tree contributes a nonzero toggle on its own row coordinates. Literal reversals preserve these differences.

Take the first $`b=\lfloor r/2\rfloor`$ positions of level one and the last $b$ of level two. Every position on one side shares a service with every position on the other. Stop just as a first tree in this biclique finishes. Every opposite tree has been touched, and at most one could finish on that edge. Every subset of the split opposite positions can now be selected, with all preceding levels occupied and all later levels empty. Each resulting ideal has a different partial syndrome because their differences use distinct nonzero tree toggles. This lower bound concerns explicit storage of the different syndromes. Other encodings can be much smaller.

The same biclique exceeds the two-use and small elimination tests. For large $r$ the middle third of an interior level also sees at least $`\lfloor r/3\rfloor`$ earlier and later neighbors surviving private elimination. Those earlier, middle and later groups induce a subgraph of minimum degree at least three. Thus incompatible opposite hard signs persist. The [layer checker](../experiments/check_attained_ideal_prefixes_on_measured_prism_layers.py) tests five orders at each of sides 4, 6, 8 and 10. At side ten it checks 1782 original logical comparisons, 32 actual partial labels at the specified cut in each order, and maximum widths 99 or 100. The growing controls use signed logical observations. Only the smaller diamond and chain tests above have a full numbered replay.

## Checks and limits

The independent finite census prices 15126 ideals on 874 permutation orders through size six. All 209 unlabelled graphs through six vertices were tested against brute transitive orientation, with 196 accepted. A signed implication loop fixes a site only by a path and a separate directed cycle identifies three sites, yielding 93312 fillings. Among 96 uncontrolled sign patterns the reader solved 62, certified 31 empty and declined three positive cases. The standard three-by-three example $`a_i\lt b_j`$ exactly for $`i\ne j`$ also fails the transitive orientation test despite its immediate implication directions. Its three special incomparable pairs cannot be reversed two at once in one extension. These are boundaries of this acquisition procedure.

Run `python3 experiments/check_weighted_order_ideals_on_measured_prism_implications.py` and `python3 experiments/check_attained_ideal_prefixes_on_measured_prism_layers.py` with NetworkX and NumPy, then `lean --trust=0 lean/WeightedPrismIdeals.lean`. The proofs above concern the specified measured prism. The [older binary implication spin ring](implication-entropy-spin-rings.md) supplies a related counting comparison on a different physical law.
