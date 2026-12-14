# Two public addresses when token choices interfere

**The paired family admits a deterministic public producer.** The input consists only of signed proper triples. Recover the marker and all sites, count the distinct extendible assignments to them, and extend any one by its rank. For each public forcing sign this gives a pair accepted by the two verifications on that sign's print. In particular, rank zero succeeds on every satisfiable member. The count concerns marker and site projections. Different token placements or field circulations over the same projection do not add to it.

## The promised source and the older procedures

Use [the paired printer](../experiments/check_the_conflicts_of_paired_demand_rows.py) at `6f84cca5`. There are $`m\ge3`$ groups, $k=15m$ tokens per side, and $n=2k+13$ sites. The root contains 43 sites and each other group has thirty. Retain the two independent charge tori per group, with an offset $`\kappa`$ and a marker $`\beta`$ entering the root only. Each nonroot group may reverse its token links independently. Optionally force the copy of the marker with a clause using two false pads. Permute the variable names, complement any variables consistently, and permute the clauses and their literal positions.

Both tokens in a pair omit the same two sites. Distinct pairs omit disjoint sites. A positive hit at $i$ forbids its partner's hit at $`\pi(i)`$, with $`\pi`$ swapping the two sites in each omitted pair and cycling the last thirteen positions. The $k(n-2)$ partner exclusions join opposite signs. The ordinary same-side collisions remain. This public formula has $`\Theta(m^3)`$ clauses. Its support, reversals, offset, marker, lane names and partner relation are all hidden.

The [numbered test](two-hits-in-the-same-token-row.md) at `f957c400` grants the capacity argument and feasibility of every allowed site distribution given the token structure. The [complete-list public solver](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md) at `1d012bbc` uses one residual per prime and arbitrary injection digits. Here the number of residuals grows, some leaves are missing, and two independently chosen legal injections can violate a printed clause.

## Recovering the obligations from the public input

Use [PairedPublic](../experiments/public_addresses_from_disconnected_demands_with_paired_exclusions.py) at `68c68187`. Run the [orientation and elimination](../experiments/a_first_public_pair_by_completing_an_unmarked_demand_sum.py) at `48dc1baf` with `multiple=True`. The [signed acquisition proof](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#acquisition) applies component by component. In particular, the extra exclusions all have a false pad. After setting pad rows aside, private prefix triples cannot repeat a pair since each successive prefix brings a fresh leaf and gate. They never enter the Latin tables. The extra pin is on the copy, outside every charge system.

Eliminate alphabet columns before controls. Each torus supplies exactly one full-support residual by its incidence rank. Thus each prime returns $m$ rows on disjoint supports and the supports coincide across the primes. Take their union. On the remaining clauses propagate the pads. The sole support member with two opposite binary wires to the same exterior name is the marker. The remaining fixed support member is the offset. All other support members are sites with at least $2(k-1)$ links.

Join private names in all-private triples and in pairs with more than one signed corner. This recovers one component per token, since the last leaf is connected to the final prefix by two opposite clauses. Different tokens have only one exclusion per conflicting pair of leaves, even after adding the partner tests. An isolated private name is a free dummy. Each link $`(d,\ell)`$ after removing the pad exposes a token choice at site $`|d|`$, made by falsifying $`\ell`$ and requiring $d$ true.

Call [align](../experiments/signs_and_capacities_from_overlapping_token_lists.py) on these lists. Two choices on one token belong to the same side, which imposes the XOR of their required raw bits on their relative orientations. All lists intersect and every site occurs. This gives one consistent orientation $`p_i`$ up to common reversal, where $`p_i`$ is the raw bit meaning positive. Separate the tokens by that orientation. A two-leaf exclusion on distinct tokens and distinct sites now gives exactly one paired conflict. The resulting forbidden relation specifies one partner per token and one common permutation of destinations from one side to the other, possibly $`\pi^{-1}`$ if the convention reversed. No search for the producer's order is necessary.

## Which projections extend

Let $`x_i`$ be one when site $i$ equals $`p_i`$. For a group $G$ write $`w_G=\sum_{i\in G}x_i`$. Substitute each raw bit as $`1-p_i+(2p_i-1)x_i`$ in its prime rows. The coefficient is constant and nonzero within $G$ after substitution. Indeed each torus sees its original sites equally, the renaming is undone by the relative links, and any extra link reversal applies to the whole group.

For each compatible raw marker value, enumerate $`0\le w_G\le |G|`$ and retain the set $`A_G`$ satisfying both local rows. Each requires just the common coefficient, the constant after substitution and the marker and offset contributions. Only the common total couples the groups. In the original token convention the root requires $`w_0+\beta+\kappa=0\bmod 15`$, and each ordinary $`w_G`$ is a multiple of fifteen, even after reversal. With $`k\le\sum w_G\le k+13`$, this forces $`\beta=\kappa`$ and total $`k+13\kappa`$. The choices $`15+13\kappa`$ at the root and fifteen elsewhere realize these totals. An opposite copy pin is impossible.

The interval is necessary because the two signs each need $k$ different sites. Here is a constructive sufficiency argument.

1. Place the first sign on its available sites. Each token misses at most two sites and each column is absent from at most one row.
2. Delete from each second-sign row its partner's forbidden destination, if present. The deleted destinations are distinct because the first placement was injective and the partner map is a permutation. Each second-sign row now misses at most three sites, and each column misses at most two rows.
3. For either placement insert the tokens one at a time. Use a legal vacant site if possible. Otherwise take any vacancy $z$, which exists since there are at least $k$ sites. The new token has at least $`k-3\ge3`$ legal destinations, all occupied. Of any three holders at least one can take $z$. Move that holder and use its previous site. This never changes the first side when inserting the second.

The [Lean theorem](../lean/PairedDemandReroute.lean) `PairedDemandReroute.extend` verifies the last insertion for an arbitrary injection, assuming a vacancy, three distinct allowed destinations and the stated three-holder condition. It proves simultaneous validity, separation, vacancy at the chosen new site and at most one displaced old token. Lean 4.19 with `--trust=0 -DwarningAsError=true` lists `propext`, `Classical.choice` and `Quot.sound`. The extraction of these hypotheses and the rest of the compiler are mathematical and executable checks.

## Counting and lifting

In any fixed order of the groups, define the suffix count given the already placed positive total $s$.

```math
 T_m(s)=[k\le s\le n-k],\qquad
 T_j(s)=\sum_{\substack{w\in A_{G_j}\\s+w\le n}}
       \binom{|G_j|}{w}\,T_{j+1}(s+w).
```

Sum $`T_0(0)`$ over the compatible marker values. The interval proof gives necessity and sufficiency for each counted vector. Unrank by subtracting the preceding summands, using the low digit in base $`\binom{|G_j|}{w}`$ for a lexicographic subset and carrying the quotient to the suffix. This is a bijection on the projected choices. After placement set all hit leaves, choose zero on each free field column, solve the stored pivots in increasing order, set dummy bits to zero and propagate all prefix and copy gates. Undo the flips and verify every received clause.

There are $O(mn)$ integer entries per marker, each of at most $n+2$ bits. Each has at most 44 summands on the promise. The two placements take $`O(kn\log n)`$ operations with sorted scans. On arbitrary proper formulas the checked local tables have at most eight Boolean coordinates. All row scans, component searches, field eliminations, sums over weights and propagations are polynomial in the formula size. The checks bound the sums by the disjoint support sizes. Invalid cases may decline. Every returned word is tested directly. The only promised NO cases are the incompatible copy pins.

For both signs of the **fresh external forcing bit**, apply the [public encoder](../experiments/compressed_public_address_on_a_verified_sat_assignment.py) to this same checked assignment and the original ordering. Within each sign, use the first half of every true chain, take its syndrome $s$, and pair it with $`s+\sigma`$ on the same print. The [exact-support verification](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) bounds both lifts by $`649KB/2^{21}+D<(KB+8D)/8`$ for $`B=Q^{80}`$ and $K=B^2$, including overhead $D$. Thus both calls verify. The [lead coordinate argument](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) also makes different projection ranks give different pairs on a fixed sign. The explicit matrix, address enumeration and both verification clocks are polynomial with the fixed exponents of that construction. The producer on arbitrary satisfiable formulas required by the [conditional route](verifying-a-public-pair-without-a-supplied-lift.md) remains open.

## Measured checks

Run the [Python checker](../experiments/check_public_addresses_from_disconnected_demands_with_paired_exclusions.py) at `03d1ee67`. It independently counts site choices by a small product, reads all recovered partner conflicts against the source, decodes the selected sites and tokens, and evaluates every original and shuffled clause. Reversal masks start at the first ordinary group.

| Groups | Offset | Reversal mask | Copy pin | Variables | Clauses | Paired exclusions | Signed marker name |
|---:|---:|---:|:---:|---:|---:|---:|---:|
| 3 | 0 | 2 | free | 30284 | 347225 | 4545 | −15370 |
| 3 | 1 | 1 | free | 30284 | 347225 | 4545 | −17050 |
| 3 | 0 | 3 | 1 | 30284 | 347226 | 4545 | −15370 |
| 3 | 1 | 3 | 0 | 30284 | 347226 | 4545 | −17050 |
| 4 | 1 | 5 | 1 | 47144 | 677472 | 7860 | 26178 |
| 5 | 0 | 10 | free | 67684 | 1182845 | 12075 | −20097 |

Each of the first two rows had 3646094697801449181732833552 projections. The first two, middle and last ranks passed. On the first input the old single-row producer declined. Matching without the partner check on rank zero failed exactly received clause 253996, $(28696,19941,19068)$, corresponding to original row 149262. Both opposite pins gave count zero and no addresses. The four- and five-group controls checked both extreme ranks.

On the two free three-group controls the signed prints each had 1959287599 labels and $`Q=2^{38}`$. These $P(2)$ values came from the actual lead bits, reading all 38 basis functionals and checking both stitches. A varying line at hash seven also gave nonzero triples in all eight tests.

| Offset | Public forcing | First rank | Last rank |
|---:|---:|---:|---:|
| 0 | 0 | 260783746159 | 181829723910 |
| 0 | 1 | 20399930236 | 78884859925 |
| 1 | 0 | 63824530858 | 263693622107 |
| 1 | 1 | 235489139385 | 23309798472 |

The literal assignment and these public coordinates were evaluated. The full incident verifier runs on the enormous expanded addresses are covered by the split proof.
