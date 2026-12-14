# How many signed words lift one demand cover?

**The original base printer is biased even for one fixed pair of check matrices and a fixed marker.** The number of extensions to all numbered variables is nevertheless computable in polynomial time given the cover. A second construction appends a fixed list of proper ternary clauses, retaining every old word under projection, and makes the count independent of the cover. It keeps the original one-sign or four-sign activation edits.

The input is the indexed [affine printer](../experiments/one_common_pair_of_checks_for_all_affine_marker_queries.py) or its [fixed-activation version](../experiments/one_pair_of_signed_demand_matrices_for_every_formula_size.py). Use the actual packet order, site masks, token bank order and numbered pool partition. The [counter and unranker](../experiments/physical_fibers_above_a_signed_demand_cover.py) take the trial bit and one nonzero combined digit per field coordinate. They do not discover an unknown chart. Grant the [independent token count](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#tokens-and-the-exact-fiber) and [paired comparison](all-placements-after-pairing-opposite-token-rows.md). The new issue is the contribution of the physical links **inside** visits to the same 133 sites.

## Original factors

The two field words determine a combined digit $`w\in\{1,\ldots,14\}`$ by the Chinese remainder theorem. The number of positive sites in that pool must be $`T=59+w=60+z`$, where $`0\le z\le13`$. There are two banks of sixty different tokens. Once the positive sites are fixed, the number of choices of destinations is

```math
 I(T)=(T)_{60}(133-T)_{60},\qquad
 (u)_v=\frac{u!}{(u-v)!}.
```

Every token has one true leaf, all prefix bits are forced ORs and the distinctness clauses are exactly injectivity in that bank. Opposite banks require opposite signs. Header pads, marker copy, constants and selector outputs are fixed on a trial. The tautological link-occurrence clauses in the header do not fix the link bits.

Consider a row at prime $q$. It begins with $q$ header signals. Each unit of centered coefficient then supplies a 135-element visit to a pool, in the **same site order** each time. A positive visit uses its signed 133 bits and the two complementary constants. A negative visit complements every signal. Thus complete visits have known weights $`T+1`$ or $`135-(T+1)`$.

The [packet writer](../experiments/mixed_charge_rows_with_both_projection_obstructions.py) splits the row every forty source signals. Each internal cut introduces $q$ fresh link bits and supplies their complements at the next packet. Summing packet equations through a cut gives the necessary and sufficient residue $r$ of its outgoing link weight, the negative of the cumulative source weight modulo $q$. The last packet checks the prescribed field equation. At a residue there are

```math
 C_q(r)=\begin{cases}
  2 & r=0,\\[0pt]
  \binom qr & 1\le r\lt q
 \end{cases}
```

choices. The two choices at zero have all links zero or all one. Any choices with the specified residues satisfy the packet totals. They do not affect later link residues. Receiving both prime rows requires the same site bits.

For each correct packet total the [actual module](../experiments/crossed_charge_graphs_with_separate_token_pools.py) has one connected cubic graph with 200 vertices and 300 edges. Choose a spanning tree. Arbitrary field values on the 101 other edges give unique remaining edge values by peeling the tree, with the last equation holding by the total. Each color is coded one-hot, each shifted alphabet is uniquely determined by the real color and driver, and all quinary prefix ORs are forced. The private variables of the template are exactly the variables of this prime's clauses outside its source and false pad. This leaves precisely $`q^{101}`$ private words per packet, independently of the link representatives. There are no disconnected dummy segments from the template's other rows. Write $`P_q`$ for the number of packets and $`L_q`$ for the number of internal cuts at $q$.

## The prefix count

For a fixed valid cover all completed visits, even across other pools, contribute known totals. Each cut lies at the end of or inside just one visit. Associate it with that visit's pool and the number $i$ of site positions already seen there, capped at 133. If the cut is in the final two constants add those already consumed to the known part. Given $k$ positives among these $i$ sites, its residue is

```math
 r=-(h+\sigma k)\bmod q .
```

Here $h$ includes all earlier complete totals and constants. In a negative visit it also includes $i$, and $`\sigma=-1`$. In a positive visit $`\sigma=1`$. The header itself ends before the first cut. The program reconstructs these offsets from the literal signal lists after removing the paired link occurrences.

For pool $j$ multiply the counts $`C_q(r)`$ of all its cuts at index $i$ into $`D_{j,i}(k)`$. Include both primes, both signs and repeated visits. The empty product is one. Define the number of remaining site and link choices by

```math
 \begin{aligned}
 F_j(133,k)&=[k=T_j],\\[0pt]
 F_j(i,k)&=\sum_{b=0}^1 D_{j,i+1}(k+b) F_j(i+1,k+b).
 \end{aligned}
```

A bit determines every cut at its new prefix. All their link choices are independent of the remaining path. Every completion appears once. This proves the recurrence and the exact original count at fixed trial and field pair,

```math
 \left(\prod_{q=3,5}q^{101P_q}\right)
 \prod_j I(T_j) F_j(0,0).
```

An invalid digit or failed total gives count zero and the constructor refuses to unrank. The work uses the actual ordered rows. A separate arbitrary permutation of the sites at every visit could couple incomparable subsets and would invalidate the one-dimensional recurrence.

## A fixed addition that retains every old word

For each link of actual weight $k$ append a free rank with exactly $`H_q/C_q(k\bmod q)`$ choices. Here $`H_3=6`$ and $`H_5=10`$ are the least common multiples of the possible counts. Summing over the old link words now gives $`H_q`$ at every prefix. For a pool,

```math
 \binom{133}{60+z} I(60+z)
 =\frac{133!}{13!}\binom{13}{z}.
```

Give it $`25740/\binom{13}{z}`$ additional rank values. The numerator is the least common multiple for all fourteen excesses. All added choices have positive integral size. For $N$ pools every valid cover therefore has exactly

```math
 K=\left(25740\frac{133!}{13!}\right)^N
       6^{L_3}10^{L_5}3^{101P_3}5^{101P_5}
```

complete augmented words. This is a separate law on a larger set. Each old satisfying word still has a lift, for example with all added ranks zero. Deleting the suffix from a uniformly chosen augmented word generally changes the relative probabilities among the old words.

The operation `unconditional(p)` builds the actual additional rows without a trial or solution. Use a ripple counter on each signed list to compute its weight. The free binary integer has width equal to the ceiling of the logarithm of the relevant least common multiple. Compute equality with each admissible weight and enforce a strict upper bound on the integer for that case. Scan its bits from low to high. At a new most significant bit, a zero threshold bit requires both a zero input bit and the previous comparison. A one threshold bit permits either a zero input bit or the previous comparison. The initial comparison is false. A threshold equal to the full capacity accepts every rank.

Each Boolean binary gate has four proper ternary clauses forbidding each wrong output. Fresh outputs and the already fixed pads allow distinct variables. The final implications use a false third literal. Gate outputs are unique. All scopes and signs in the added list depend only on the ordered site and link names. In particular, the dummy values used to size a list are not pins.

| Local list | Added variables | Added clauses |
| --- | ---: | ---: |
| Pool | 2,332 | 9,282 |
| Three links at a cut | 32 | 120 |
| Five links at a cut | 71 | 274 |

This costs linear size in the old base print. It preserves the [one- and four-sign activation alternatives](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md#fixed-positions-in-the-signed-print), including the signed literal and pair counts in balanced mode. No independence of the added clauses from the old truth values is required. There is no claim here that the added gates preserve a later regularization or a separate field relaxation.

## Exact access

At each pool select the next bit by subtracting the preceding branch count. Within the chosen interval, successive remainders specify the link words at the cut and, when present, their extra ranks. The quotient selects the suffix. After all sites, use another digit for the pool rank and successive digits for the two injections, each time selecting an unused destination in its bank. For every packet take 101 digits in base $q$ and solve the tree. These operations give each complete word exactly once. The implementation checks the original clauses on the result, then the new rows if requested. All arithmetic has polynomial bit length since the counts are bounded by powers of two in the printed number of variables.

Consequently the [unique affine lift](one-affine-cover-or-four-homogeneous-covers.md) and the augmented base printer give exactly $K$ full witnesses above each named satisfying source assignment with the requested marker history. Conditional sampling is exact in expected polynomial time using fair bits and rejection from the next power of two. After $k$ independent attempts the failure probability is at most $`2^{-k}`$. The uniform law projects uniformly in the other direction. There is no procedure here for finding the first source assignment.

## Raw checks

```sh
python3 -B experiments/check_how_many_placements_lift_one_demand_cover.py
lean --trust=0 -DwarningAsError=true lean/BalancedPhysicalPlacements.lean
```

The [checker](../experiments/check_how_many_placements_lift_one_demand_cover.py) starts with the unmodified row $`(1,-1)`$ with target zero at both primes and marker zero. All fourteen pairs of equal nonzero digits work. Their original counts have fourteen distinct residues modulo 1,000,000,007. The first two have 4,225 and 4,232 bits with residues 140434816 and 76246684. Even for the first digit and first pool, putting the sixty positives first or last gives respective link factors 96 and 3,600. Each original count was also computed by jumping between cut positions with binomial coefficients.

There are seven packets per prime. The augmented count has 4,265 bits and residue 328849020 for all fourteen inputs. At the endpoints and one interior rank for each of three digit choices, all nine original 90,387-bit words passed 1,338,338 clauses apiece. Those words were also extended with zero ranks. Nine newly unranked 95,669-bit augmented words passed all 1,359,266 rows apiece. Every tested rank immediately outside a local cutoff, after recomputing the unique gate outputs, fails exactly one additional row.

On the fifty-group unexpanded [masks 251 and 223](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md#reproduction) the same 597,272-row suffix was produced on the unsatisfiable mask 255 without a witness. The augmented count at the chosen cover has 190,589 bits. Each 3,214,074-bit word passed all 41,213,028 clauses in single mode or 41,213,078 in balanced mode. Switching the final missing clause changes one or four signs respectively. The stale word loses exactly one row. The experiment uses the actual small outer print, without allocating its asymptotic matrix enlargement.

[Lean](../lean/BalancedPhysicalPlacements.lean) checks both link histograms, all local rank products, the site and injection product for every admissible total, the quotient and remainder bounds and the one-bit comparator induction step. The five declarations replay at trust zero using at most propositional extensionality and quotient soundness. The full clause bijection is a mathematical argument with the signed checks above.
