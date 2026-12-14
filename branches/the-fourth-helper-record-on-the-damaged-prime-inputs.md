# The fourth helper record on the damaged prime inputs

The two signed inputs in [the prime comparison](a-first-public-pair-when-every-local-record-admits-integer-weights.md) pass every claimed supported single pin. **Exactly one more pattern per internal disjunction survives** on the raw clauses. Each such pattern rules out any genuine solution of its own group. On the order-eleven prints these are 847 extra records on each sign. The prior claim at `3efc7242` requires only a surviving subset.

I use the [constraint pinning and supported integer definitions](a-first-public-pair-when-every-local-record-admits-integer-weights.md#which-tests-survive) there. On the current tables pin one record to mass one. Require consistent unary marginals and total mass one in each of a rational nonnegative system and a signed integer system. The latter can use only records with positive rational weight. Remove failed pins and repeat. All surviving certificates below use only the indicated supports, including on the pinned table. Induction therefore protects the supports in every round, both for LP pruning followed by the supported integer test and for running both at each pin.

## A direct certificate on the uncleaned tables

For the [given prime tori](a-first-public-pair-when-every-local-record-admits-integer-weights.md#the-two-formulas), retain the whole Latin table $R(i,j)=(i,j,F(i,j))$ and its extra $E=(u,v,w)$. Find $a$ by $F(a,v)=w$. For a column $j$ the following combination of point masses preserves total weight and the first two marginals.

```math
             [E]-[R(a,v)]+[R(a,j)]-[R(u,j)] .
```

It moves one unit of the last marginal from $F(u,j)$ to $F(a,j)$. This permutation of the final symbols is a single cycle. In the hidden addition table it is translation by a nonzero element of the prime field. Independent relabellings preserve cycle lengths. Any permutation of the three roles still gives a translated Latin square after renaming, so no ordered roles or digit names are required.

* Begin with weight $p$ on each Latin record. Add the displayed combination for every $j$. The last marginal also stays fixed in the sum. The extra now weighs $p$, the record $R(a,v)$ weighs one, and the $u$ row has entries $p-1$. All other entries are positive. Divide by $p^3$ for uniform marginals.
* For integer marginals at $(x,y,z)$ begin with $`[R(x,y)]`$, then follow the permutation until reaching $z$ from $F(x,y)$. At most $p-1$ combinations suffice. Even a forbidden triple has these point **marginals**. Its own coefficient remains absent.

At an actual allowed table pin use its point mass, including when it is the extra. For a unary pin use just that one group. Every other incident table has one fixed group and allows the uniform conditional Latin permutation on its two free groups. The conditionals are supported by real records, so no extra is needed there. Peel a leaf edge at a time from the graph of these pairs. On reinsertion the other endpoint and the pinned digit determine the leaf by Latin lookup. Remaining sites can start at arbitrary point masses. This gives consistent integer targets for every untouched table. It uses the [conditional forest fact](a-first-public-pair-when-every-local-record-admits-integer-weights.md#after-a-pin), which I also tested by actual elimination. Work per table and target is polynomial, using $O(p^2)$ storage and at most $O(p)$ updates after indexing.

Projecting a chosen group to its indicator and helper bits gives the three usual records of each local Boolean clause. Every satisfying cross pattern has a preimage in the uncleaned table, as in the parent. Push the weights forward using these maps for all ordinary pins, including unary pins and the unique padding assignment. Both marginal consistency and the support implication survive pushforward.

## Exactly which raw records survive

In disjunction order the internal clause has form $`(\neg z_{i-1},x_i,z_i)`$. Here $`x_i`$ means the signed indicator of a letter. With one hit in the group the true literal is respectively the first, second or third according as the chosen letter is before, at or after $i$. The additional truth pattern is $(1,0,1)$. It asks for a hit strictly before and another strictly after the clause. No legal single letter realizes it.

Pin that pattern. Let $a,b$ count the strictly earlier and later letters. Both are at least two and $a+b=p-1$.

1. On the disjunction chain alone choose one uniform earlier and one uniform later hit independently. Use the two ordinary helper assignments on the respective halves and keep the middle indicator false. This gives the pinned record, and all other disjunctions have one true literal. Use any one such pair for integers. Outside this group use uniform single choices and arbitrary integer single choices.
2. At a pairwise exclusion with fixed false padding, let the two hit probabilities be $s,t$. Give weights $1-s-t,s,t$ to no hit, first only and second only. These are nonnegative since each hit probability is at most one half. Use the same formulas on the deterministic integer choices. When the integer choices collide the weights are $-1,1,1$. The rational no-hit coefficient is then positive because $`1/a+1/b<1`$. If a pair has rational sum one it consists of the two options on a single two-letter side, so exactly one is selected in the integer witness. Every used singleton has positive rational weight.
3. Each cross clause forbids three hits. Give each singleton its marginal and put the balance on no hit. The total marginal is at most $`1/2+2/p<1`$ since the three groups are distinct. Apply the same rule to the integer choices. Only a positively weighted singleton can be chosen, and the rational balance is strictly positive.

This constructs both systems with a common unary law within each system, even though no global word can obey the pin. In particular the cross-clause step uses no digit equations.

For the reverse inclusion, pinning any record of a padding triple fixes all three bits. Six other exclusions on those same bits leave only the unique padding word among satisfying records. Once these supports have been pruned, every pair exclusion enforces at most one hit. Its three remaining patterns all occur. Pin any disjunction pattern with a true indicator and all other indicators are forced false by those pair exclusions. Along the chain the wire values are now uniquely forced from the two ends. Each forcing step is valid in the LP since a fixed value holds on its entire positive support. Thus the record must be the ordinary one. With no true indicator an endpoint disjunction has just one possible true wire, and an internal disjunction can have either or both. These are exactly the listed patterns. Both values of each nonpadding bit appear in ordinary group completions. The argument establishes the full fixed point for this clause presentation, with no higher-order joint consistency assumed.

## Numbered checks

[The independent checker](../experiments/check_integer_support_on_the_actual_damaged_prime_clauses.py) at `c4e63814` imports only the [signed pair generator](../experiments/check_public_pairs_when_integer_weights_extend_every_local_record.py) from the original comparison. It identifies padding by repeated scopes, reads the pair cliques, exhausts the private wires and reconstructs the 242 relations by exclusion. On each 300,329-clause input it checked all 322,102 point prescriptions, 1,331 unary pins and 29,524 table pins. The tables of scope $(0,7,98)$ included $(-2001,681,-162)$ as the extra and lacked $(-2301,-2281,-1670)$.

The YES clause $(1957,1542,-2129)$ admitted the extra literal pattern $(1,1,0)$ in printed order. The two pools had sizes four and six. On NO the clause $(1034,-1957,-1322)$ admitted $(0,1,1)$ with pools seven and three. Every one of the 847 helper tests per sign required exactly one negative no-hit weight on a local pair in the chosen integer extension. Testing the shared cross-weight rule for every possible marginal scale avoids solving millions of separate linear programs. The final number of surviving ternary records per sign is

```math
              7+3\cdot7744+847+7\cdot292578=2072132 .
```

Finally, enumerate two partitions of a nine-set into three lines each, with one point at each intersection. For each pair of first and second row choices, intersect the three masks of third-row choices allowed by the columns. Use all 122 actual records per line throughout. This costs $O(p^6)$ elementary tests per grid even without bit packing. There were 121 grids on each input.

| Completions per grid | YES grids | NO grids |
|---:|---:|---:|
| 0 | 0 | 1 |
| 1 | 0 | 3 |
| 12 | 0 | 1 |
| 14643 | 3 | 0 |
| 14645 | 83 | 81 |
| 14656 | 27 | 27 |
| 14667 | 8 | 8 |

Thus the nine-site obstruction survives literal restriction to the supplied tables. The comparison concerns single-record feasibility and this particular family. The parent's public pair construction and the question of finding a pair on unrestricted YES inputs are unchanged.

```sh
python3 -Bu experiments/check_integer_support_on_the_actual_damaged_prime_clauses.py
```
