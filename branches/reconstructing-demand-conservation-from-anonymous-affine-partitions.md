# Reconstructing demand conservation from anonymous affine partitions

**The extra literal table can be removed.** The [earlier shuffled comparison](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#what-was-executed) supplied ternary exclusions on true-literal coordinates to its fast field calculation. Here the signed restrictions themselves are recovered. Across the 43-site signings this identifies all 121,297 distinct forbidden assignments in the actual shuffled coordinates, then returns opposite decisions on the two signs.

There are two different data paths.

* From the numbered matrix, syndrome, mark and budget, after validating a layout, keep just the affine diagonal map, the affine marker and a graph of identically zero pair products. This suffices for a polynomial decision on the prescribed shuffled charge family. The proof below does not reconstruct the SAT grammar from this map.
* The large numerical tests use a particular **weaker relaxation constructed at the producer**, with an anonymous affine coordinate system and a sparse subgraph of zero products. No partition, literal name, sign convention, ternary test or flow chart goes to the receiver. This specific representation permits a fast reconstruction. The relaxation has more parameters and fewer forced relations, which helps distinguish some roles. I do not assume an algorithm to undo general affine elimination and obtain this representation from the matrix.

Discarding everything else can lose a bit even with a valid numbered layout. Four pairs of small physical examples below have exactly the same reduced observation with opposite correct answers. The results concern given addresses. They do not produce an initial pair from an arbitrary public formula.

## An exclusion by a binary affine identity

Write $`a_i`$ for a numbered bit, an affine form on the same binary parameter space as all other bits. A conflict $`i\sim j`$ certifies $`a_i a_j=0`$ on all actual solutions. A set of pairwise conflicting events whose affine sum is one is a partition on actual solutions. For the present inference one needs less. Under a proposed setting, let $D$ be a set of labels each forced to zero by a conflict with some prescribed positive event. If the constant one is in the binary span of $`a_j`$ for $`j\in D`$, the setting is impossible. This is just Gaussian elimination. It requires no partition search.

The distinction matters for the [seven odd record masses](one-missing-record-in-the-two-charge-shift.md#why-the-earlier-exclusion-works). Seven ones give the forbidden corner's singles and pairs in the binary field, yet they cannot all be actual Boolean event values under the conflicts. The [first check](../experiments/check_affine_cover_against_seven_odd_record_masses.py) enumerates anonymous cliques through size seven, testing both disjointness and the affine sum. On a shuffled one-clause instance it finds three two-way oppositions and one seven-record partition. For all eight orientations the three chosen literal events cover the partition exactly at the forbidden setting. Of 64 settings, eight are excluded. Omitting one record from coverage without checking its affine sum could also exclude a legal assignment in each of 56 controls. The large algorithm never performs this $O(L^7)$ search.

## From the public numbered input

Use the [validated layout](one-bounded-integer-from-the-numbered-cubic-syndrome.md#what-the-input-determines) on $(M,s,p,N/8)$. On each admitted layout retain the forms $`a_i=T_{iii}`$ and $`m=z_p`$, and every pair for which $`T_{iij}`$ or $`T_{ijj}`$ is identically zero. Each listed pair is a sound conflict by the short-word rank-one implication. The [reduced entry](../experiments/diagonal_columns_and_zero_products_in_one_numbered_layout.py) uses no other tensor entries after this extraction.

Try the two values of $m$. As before, build tables on up to three labels and permanently impose all singleton conclusions until stable. Here a trial $`a_i=b`$ adds only

```math
 a_i=b,\qquad
 a_j=0\quad\text{if there is a }v\sim j\text{ with }
               a_v\equiv a_i+1+b
```

over the binary field. So testing zero uses every available affine complement as a positive trigger. Combine these equations simultaneously and test affine consistency. Only diagonal forms are pinned. **There is no imposed equation for an entire tensor slice.** There are $O(L^3)$ tested scopes per round and at most $L$ rounds adding new fixed bits, all using polynomially many affine operations on the written parameters.

Apply the [support rule](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#actual-inputs-and-two-proposals) to the resulting pairs. Pass those proposals and the tables to the same [two field projections and real interval test](one-bounded-integer-from-the-numbered-cubic-syndrome.md). A short solution witnesses every stage on every admitted layout, including all equations for any proposed list, so spurious lists cannot remove it. On a reachable input return a unique survivor, otherwise abstain.

### Why this recovers the needed restrictions

On the genuine layout the block XOR identities, complementary variable labels and conflicts are [tensor consequences](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#deriving-the-local-tables) before probing. Each setting violating an old clause zeros all seven of its records. Thus all literal exclusions are present or strengthened. Likewise the three padding bits, the two marker implications and the last signed control are resolved. A positive record forces its three assignments by the conflict with each opposite literal. A literal leaving just one compatible record of a block forces it by the same XOR. This includes all the needed token-to-site record equalities.

For the reverse inclusions used to preclude spurious identities, take the [local flow laws](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#why-extra-binary-consequences-are-safe) on the fixed or growing family. Every single or pair in their support lifts to a binary solution with those bits prescribed and the corresponding slices fixed. Thus any affine equality or opposition of two diagonal forms holds on the local law. A certified zero product never has both labels true there, since their doubly pinned lift would have the repeated-index entry equal to one. By consistent triple marginals, a positive trigger forces the zero of each of its neighbors on the support.

Now fix a supported trial on up to three labels. Freeze the control values and full incident readings realizing those labels, as in the local law construction. Every forced neighbor has zero conditional probability. Indeed each single additional observation restricts to the just-established implications, using at most four owners. The odd-denominator binary lift of the conditioned cubics has zero diagonal there, simultaneously for all these neighbors. Previously inferred pins and their consequences are deterministic on the support by induction, so the lift also obeys them. Hence these trials survive. A positive event of probability one is fixed by the constant clauses or comes from an all-fixed record and is resolved by the same argument with block sums.

This proves both sides needed for the shuffled selector, including the thirteen-copy bound on other high events. It also gives the support needed for the [single-relation argument](one-bounded-integer-from-the-numbered-cubic-syndrome.md#finding-the-expression-without-being-told-it): each field's one-prime completions use the very same local patterns. The quadratic token directions are justified by the original clauses and the exact diagonal copy equations. Therefore the decision carries over for both fixed signings and all positive multiples $k$ of fifteen with $2k+13$ sites. At fourteen sites the opposite pin has a genuine witness. No correct-layout assertion about reordered *physical* columns beyond the validated layouts is needed.

## A sparse numerical interface with no named blocks

The [test generator](../experiments/check_untyped_partition_demands_after_an_arbitrary_shuffle.py) passes just a list of affine forms indexed by the permuted diagonal names, unordered zero-product pairs with shuffled endpoints, and one affine marker form. There is no variable prefix, list of positive literals, block boundary, pair within a block, ternary restriction or list of demand IDs. The graph retains **every conflict between a record and a disagreeing variable label**, with no other edges required. This coverage is a promise of the numerical comparison. It supplies real information.

Here is the affine relaxation used in these tests. Introduce free binary symbols for the variable singles and for their unordered pairs appearing in a clause. On one ordered triple write $`p_{\varnothing}=1`$ and $`p_S`$ for these symbols for $`1\le |S|\le2`$. For a setting $v$ with one-set $I(v)$ let

```math
 H_v=\sum_{I(v)\subseteq S\subsetneq\{1,2,3\}}p_S,\qquad
 A_{d,r}=H_d+H_r\quad(r\ne d).
```

A variable contributes its two literal forms $`p_i`$ and $`1+p_i`$. A clause missing $d$ contributes seven $`A_{d,r}`$. The generator changes the entire parameter system by a shared invertible binary shear, translation and permutation. The label order and the order of these parameter coordinates need not agree. Bit zero in the form encoding denotes the constant one.

These are necessary diagonal relations. For a real triple of Boolean values, $`H_v`$ is its point indicator at $v$ with the common cubic monomial removed. In a satisfying assignment the missing indicator vanishes, so $`A_{d,r}`$ equals the indicator at $r$. The same formal relation on diagonal masses follows before shortness from [the block sums on singles and pairs](two-charge-moments-after-a-third-cubic-probe.md#what-the-third-physical-bit-changes). Indeed the eight indicator masses, extending the missing one by zero, are determined by binary inclusion-exclusion on their moments. Each includes the same triple moment. The missing entry fixes that moment to $`H_d`$. The relaxed symbols need not satisfy all global constraints on the true projected moment system.

### Recovering each corner, even on repeated scopes

The [decoder](../experiments/numbered_affine_partitions_of_demands.py) hashes forms and detects their complements by toggling their constant. **The complementary pairs are exactly the variables.** To see this, specialize the free symbols to the singles and actual products of uniform independent Boolean values, without imposing the formula. A record form is one on two of eight local assignments, hence has mass $1/4$. It cannot complement any other record or a literal of mass $1/2$. Different variable pairs have distinct affine axes.

Each remaining name has three incident variable labels. Their *mates* give the assignment necessary when the record is active. This supplies the unordered triple of variable pairs and a setting $r$ in an arbitrary current gauge. Group all records of that triple together, across every occurrence and signing. Test each corner $c$ by asking whether the forms of the records with $`r\ne c`$ span one.

* If some clause on this triple excludes $c$, its seven records all disagree with $c$ and sum to one. This follows by cancellation of all proper nonconstant terms in $`\sum_v H_v`$.
* If every such clause permits $c$, evaluate the free symbols on that triple at $c$ with genuine products. Every disagreeing record then vanishes, so no sum of these forms gives one. The assignment used to separate the span need not extend to the rest of the formula.

This recovers exactly the set of missing corners for each triple. For seven records reporting seven different settings it suffices to check their XOR and take the remaining setting. The [Lean proof](../lean/AffineDemandCover.lean) checks the actual six-coordinate forms at all 64 points and their values on the eight product evaluations. `AffineDemand.cover` proves the equivalence for any set of forbidden corners, allowing the linear combination to mix records of different clauses. A duplicate adds no new generator.

### Choosing the signs needed by the field comparison

The prior [signed Latin calculation](one-numbered-demand-support-in-two-independent-eliminations.md) starts from signed clauses. The arbitrary gauge at this stage need not have the right alphabet orientations. Use the following facts specific to the registered generators.

1. One scope has seven distinct forbidden corners. Orient its three padding names so that its surviving pattern is zero. Identify the marker by its affine form. From now on use distinct forbidden settings, ignoring copies.
2. In forbidden corners on triples *disjoint from the pads*, count occurrences of each pair of signed events. A pair occurring at least twice identifies positive color indicators. At a vertex each pair of indicators on different incident alphabets occurs in $q-1$ forbidden triples with the same values of that pair. Conversely the three-indicator at-least-one corner occurs just once within an alphabet. Each signed pair in a shift occurs once, since the true and false settings of the control use different permutations, displaced by one. A shift meets the input and output of that same shift, which never appear together in a vertex conservation triple. OR clauses use fresh prefixes and only their first step can pair two indicators of the same alphabet. The three-color and five-color chain constructions are disjoint. These exhaust the pad-free triples. Every tag is used at a vertex.
3. For a token leaf, its positive event appears in at least eight distinct pad-touching forbidden corners and its opposite in fewer than eight. There are $k-1$ same-sign collisions and the link. The last leaf can also occur in the final complement. Every prefix is below eight on either side, since only its definition, its next step or the final complement can contribute. Each free demand in the token family has $k$ links on each side. Colors and padding already have orientations. This rule orients all token leaves without ordering their destinations.
4. On pad-free triples propagate from two known false inputs to a true third event. In the chain clause $`x\lor y\lor\neg z`$ the missing corner has this form, so induction orients every prefix. A shift always has a known true tag, preventing incorrect propagation to an unknown control. At a conservation or three-color at-least-one clause all signs are already determined. Remaining controls and segment bits may use either orientation.

Now the all-negative nonpadding ternaries give the signed Latin reader exactly its original vertex constraints. The one-hot checks and verification of the affine laws still run. In particular a chosen sign of a demand can interchange the two rows of a shift. The two equations must be re-derived in that same gauge. No hypothesis on the shape of coefficients in these coordinates replaces the field comparison.

### Recovering the actual support and cost

After propagation from the marker and padding, emit the complementary pairs and the implications from every remaining record to its assigned events. If only one record in the entire group can realize an event, the converse holds by an affine cover. Include implications from the two-variable exclusions after substitution of the fixed values. This is enough for [the shuffled selector](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md). The growing links have separate triples, so both polarities still have all $k+1$ copies. In the fixed case the two-variable exclusions mark the nonconstant indicator and prefix components, including the final pair of complementary clauses. Free-segment records have distinct scopes. Records not removed at this stage still imply each of their unfixed assignments. The earlier bounds on complementary copies apply to this subset of implications.

The [joined calculation](../experiments/check_shared_demand_supports_without_a_literal_chart.py) then uses the actual representatives, signed equations and alias identities, including the offset under a common reversal. It sends the field signs to the [token certificate](two-token-capacities-after-every-prefix-is-shuffled.md), checking the same sites and integer range. All answers are compared with original names after the two calls. Full tensor trials are absent on this path.

For $L$ labels the sparse table has at most $3L$ edges and at most $L$ triple groups. Even with dense affine coordinates of width $D$ the complement and incidence operations are polynomial in the displayed length. Eight eliminations per group take at most $O(LD^2)$ binary operations in total by dense row insertion. Sign counting, sorting and at most $L$ propagation scans are polynomial. The alphabet checks enumerate assignments on at most eight local names and fit constant-size laws before field elimination. The inherited token tests use reachability and rational elimination. The finite program packs indices below $`2^{30}`$ and uses assertions to validate the promised grammar. Failed parsing is inconclusive. The general written-input decision above has no packing cap and does not invoke this grammar.

## Executed comparisons and the lost bit

[All six sparse inputs](../experiments/check_untyped_partition_demands_after_an_arbitrary_shuffle.py), `f27415ce`. Both signs use seed 276373. After both trials the harness compares **every** inferred missing assignment, in permuted coordinates, against the hidden clause list with duplicates removed. It separately checks the recovered IDs, signs and offsets at both primes. The following counts apply to each signing.

| Free sites | Forms | Unordered conflicts | Variables found | Distinct triples | Distinct forbidden settings |
|---|---:|---:|---:|---:|---:|
| 13 | 239,985 | 696,171 | 3,964 | 32,513 | 32,835 |
| 14 | 240,317 | 697,095 | 3,976 | 32,555 | 32,878 |
| 43 | 886,405 | 2,568,615 | 15,100 | 120,243 | 121,297 |

At thirteen both opposite pins are excluded. At fourteen both remain possible with opposite count zero in the selected gauge, which is fourteen in original variables. At 43 the first three selected names are 1075, 2277, 2823. There are 41 record choices and 19 sign reversals. With $`\kappa=0`$, marker zero gives candidates 13, 28 and 43, of which only 28 survives. With $`\kappa=1`$, marker one gives 0, 15 and 30, of which only 15 survives. Both wrong trials yield 14 and 29, outside $`[15,28]`$. All 255 nonempty sets of missing corners on one triple were recovered in an additional 1,152-clause test with deliberate repeats. The large full matrices are not materialized.

[Raw controls](../experiments/check_diagonal_columns_before_probing_tensor_slices.py), `bab1f23e`. On the one-clause input the reduced trial excludes exactly the missing corner in each of eight orientations of the three pairs for all eight clauses. Removing the zero products in the same 64 trials permits every corner. This is a control on the procedure. The following stronger failure concerns every reader given just the reduced observation.

Use the miniature 1,130,296-row public layout with budget 141,287. Swap columns 0 and 1152 inside the first 8,311 positions, and set $p=0$. For each of four cube inputs, lift a word, then toggle just the mark to produce the other syndrome. Both actual words have weight at most 133,266. In the unique tested layout the two diagonal forms are the same constants $a,b$ for both syndromes. The marker has the *same* parameter name and constant part in binary elimination, encoded by 2. The zero-product graph is empty. Nevertheless

```math
                  T_{001}=T_{011}=m+c,\qquad m=ab+c
                  \quad\text{on every short solution},
```

where $c$ is the toggle. The first equality is checked on the affine space of the retained check rows and the last follows by rank one. The two values of $c$ give opposite correct answers. Thus this compression alone loses an indispensable bit on the miniature family. The single additional coefficient $`T_{001}+m`$ restores all eight answers, confirmed also by the [original slice entry](../experiments/shuffled_diagonal_supports_of_shared_demands.py). The syndromes before compression are different.

All three Python checks (`3fc19a6f`, `bab1f23e`, `f27415ce`) passed under `python3 -Bu` with NumPy in the clean `f27415ce` archive. The 25-line sparse output matched the working replay byte for byte. [AffineDemandCover](../lean/AffineDemandCover.lean), `c8140176`, passed in the same archive with Lean 4.19 and mathlib `c44e0c8e` using `lake env lean --trust=0 -DwarningAsError=true`. The point and block identities use `propext`. The span equivalence adds `Classical.choice` and `Quot.sound`. Reconstruction, the numerical interface, and the transfer to the full affine law are mathematical arguments.
