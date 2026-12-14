# The offset and the placement at thirteen demand units

This independent check of the [single-count result](which-single-integer-counts-can-exclude-a-demand-trial.md) grants the interval and projected-space hypotheses and the search theorem at `ed3b1bdd`. It tests the actual returned integer against the uncentered equations and distinguishes an attainable count from one obtained by real interpolation. The latter distinction matters even for primitive coefficients.

## Keeping the raw offsets

In the [numbered generator](../experiments/two_centered_tests_and_a_mixed_charge_with_thirteen_units.py) take one pair of auxiliary groups. Use both fixed signs and the two marker trials on each print. Sum the packet equations over the integers along each linked sequence. The two occurrences of a link bit contribute $x+(1-x)=1$. Each junction therefore adds $q$ to the constant. Keep this term and the additive one from every actually complemented literal. In particular the fourth copy coefficient at five and the one copy coefficient at three act on the very same numbered variables. Enumerating the affine spans, constants included, gives exactly the two projected spaces from the signed template method, of sizes nine and twenty-five.

Independently mix each pair of rows by an invertible matrix in its field, append a redundant negative row, permute the numbered sites and groups and try all sixteen reversals of the four groups. Give these inputs to [one](../experiments/one_decisive_count_from_independent_demand_intervals.py). To check its answer, enumerate the multipliers for the two original uncentered equations $`u z+u_0=v z+v_0=0`$ at each prime. Use only the coefficient constraint $`\alpha u+\beta v=w`$ on the returned vector. There is exactly one multiplier pair. The independently computed residue is

```math
     \sum_i \max(0,-w_i) - \alpha u_0-\beta v_0 \pmod q.
```

A second check evaluates the literal copies on a genuine placement for that field. The two placements need not coincide. In particular a rigid pool contributes to the coefficient check even when its oriented size of sixty disappears modulo both primes.

For each pool start at all oriented zeros and sort the cost changes of turning on each site. For each allowed cardinality take the corresponding cheapest or dearest prefix, then optimize over cardinalities. This gives both extrema on actual words. The [checker](../experiments/check_unreduced_offsets_at_thirteen_demand_units.py) at `5250d101` tested 384 calls, with the following results on both fixed signs.

| Source | Exclusions among 128 calls | Attained endpoints for each returned total | Base clauses checked per positive word |
| --- | ---: | --- | ---: |
| Whole groups | 64 | 360 and 373 | 2,921,602 |
| One more available site | 0 | No exclusion | 2,925,786 |
| Nine sites and one site | 32 | 60 and 73 | 2,456,448 |

All 96 exclusions used both residues correctly. The last row needs individual site weights. At width fourteen the opposite trial allows excess counts $(10,1)$, and both trials on both signings passed the original clause checks. Across the three sources eight full base words were checked. This comparison includes arbitrary sign masks chosen by the fixed seeds, the packet template calculation and the explicit token clauses. It grants the independent interval bounds without constructing the much larger regularized Gram systems.

## Holes even with coprime coefficients

On the whole-group wrong trial write $a=A-60$ and $b=B-60$. At $E=R=60$ the excess constraint is $`a+4b\equiv-1\pmod {15}`$ with $`0\le a\le9`$ and $`0\le b\le1`$. Take multiplier $j$ and the representative $h$ of $4j$ in $`[-7,7]`$. Subtract the known integer translation of the count, including rigid terms and complemented copies. The resulting total $ja+hb$ must be $-j$ modulo fifteen. For the nonzero multipliers up to sign, enumerating twenty pairs gives these numbers of **distinct** congruent values.

| $j$ | $h$ | In the real interval | On placements |
| ---: | ---: | ---: | ---: |
| 1 | 4 | 0 | 0 |
| 2 | −7 | 2 | 0 |
| 3 | −3 | 3 | 3 |
| 4 | 1 | 2 | 0 |
| 5 | 5 | 3 | 3 |
| 6 | −6 | 5 | 3 |
| 7 | −2 | 4 | 0 |

For example $2a-7b$ ranges from $-7$ to $18$ and the residues admit $-2$ and $13$. The even values require $b=0$, hence are nonnegative. The odd values require $b=1$, hence are at most eleven. Neither candidate occurs. Yet mixing the two endpoint witnesses with respective upper weights $1/5$ and $4/5$ realizes them as real totals. The coefficients are coprime. Dividing out a common factor would miss this obstruction.

A supplied scalar can also be checked directly on the placements under this interval promise. Within a pool record the attainable residues modulo fifteen indexed by the number of positives used so far. Advance by the two literal costs, discard out-of-range final cardinalities and add the surviving residue sets across pools modulo fifteen. Induction on the sites proves exactness for the independent placement test in $O(n^2)$ operations with a fixed residue alphabet. This check ignores any other field rows. A surviving placement need not satisfy the full input. The parent search is for a scalar excluding even real interpolation and its scope is unchanged.
