# Which reset first distinguishes the two public words?

16 December 2026. Family 947, BIAS. A uniform program can take a whole sequence of partial assignments and make a single [corrected parity](two-public-words-with-a-local-correction-to-the-cut.md) without finding either full word or knowing which assignment matters. On the [large unequal-dimension test](why-an-affine-symmetry-can-fix-both-public-words.md) this works even when the certified affine exchanges all fail. On a different family a correction on two positions improves the exponent in the number of bits used at one step. There is still a promise on the available partial assignments.

## How to use a reset

In a proper ternary formula first replace any two clauses differing just in the sign of one position by their common binary clause, taking all such consequences and discarding subsumed triples. This is a single equivalence-preserving pass. All positions remain, even if no longer mentioned. We use no unit clauses initially.

An **autarky** assigns a nonempty set $S$ and satisfies each clause it touches by an assigned literal. We call the operation of writing those values and deleting all touched clauses and the assigned positions a reset. It is eligible here if the entire assignment is obtained by unit propagation from a list of one to $k$ signed pins in $S$. Keep the list in order, with no repeated position. Test this directly by propagating and checking the resulting assignment. The formula for the next test contains just the untouched rows.

Grant [Kullmann and Shukla, Lemma III.1 and Theorem III.2](https://theory.stanford.edu/~barrett/fmcad/papers/FMCAD2019_paper_90.pdf), including confluence for unrestricted autarky reduction. Their Section IV assumes composition and preservation under clause deletion for autarky systems. Our bound on the number of starting pins can be lost under composition, for example on two independent free bits with one pin allowed. Deletion may remove a clause needed for propagation. Grant also [Heule, Kiesl, Seidl and Biere on propagation redundancy](https://fmv.jku.at/papers/HeuleKieslSeidlBiere-HVC17.pdf#page=4), including overwriting values to restore satisfiability. The earlier [physical autarky test](sat-autarkies-from-locally-maximum-physical-service.md) extracts a subassignment from given values. Here we have to obtain values from the actual clauses and choose a cut on the initial positions. No priority claim.

Deletion projects the current set of solutions onto the remaining positions. The image is exactly the solution set there, since every solution of the smaller system extends by the reset. Lifting after projecting writes the reset on $S$. This map on solutions is idempotent. If it preserves the count, it fixes every solution.

Suppose there are exactly two initial solutions. Before the first step reducing the count, every value written agrees with both original words. At that step the words differ only on its assigned positions. One of the words agrees with the entire reset and the other must differ on **at least one starting pin**. Otherwise unit propagation would force that reset on both. All later positions agree between the original words. Every subsequent reset fixes the remaining single solution. We call the count-reducing step a merger. No counting oracle is used.

**Every maximal eligible order reaches a merger if any eligible order can.** Suppose a maximal order keeps both solutions and deletes $B$. In particular it writes only values shared by both. Every original clause touched by $B$ is satisfied by some literal in $B$ at those values.

Take an order that reaches a merger, ending at that step, and choose the original solution agreeing with those resets. At least one step writes outside $B$ since the original solutions differ outside $B$. Consider the first such step. All earlier steps of that order wrote within $B$. Its assignment outside $B$ is an autarky of the first order's final residual, since every residual clause touched was present at this step and involves no position in $B$.

Keep only the starting pins outside $B$. No row used to propagate a value outside $B$ could have touched $B$. Such a row would already have a true literal of $B$ at the chosen solution, whereas all its literals other than the one being forced must be false there. Thus the kept derivation still works, including its starting pins. Also, propagation from pins inside an autarky on a formula without units cannot escape its values. Each first touched row already has a satisfying literal in the autarky, which must be the one forced if all others are falsified. Consequently the kept pins derive exactly the restricted assignment. There must be at least one such pin since a nonempty assignment was derived without initial units. This contradicts maximality.

The proof also works with a supplied polynomial list of pin sets, of possibly logarithmic size each. Allow each listed set to be restricted to the remaining positions at every step. Try all signs there. For fixed $k$ simply enumerate all sets of size at most $k$. Each scan uses at most $`\sum_{i=1}^k 2^i\binom ni`$ propagation tests on $n$ names, and each successful scan deletes at least one name. For a supplied list use its length times $`2^k`$ in place of this count. The restricted list used at the projected step above is present because all the earlier deletions in that order were inside $B$.

There need not be a unique residual. On eight bits take the [fixed proper formula](../experiments/testing_public_exchange_directions_after_hidden_gates.py) with one clause per triple and unique word 85, in low-bit-first indexing. A ninth variable implies each of the eight correct values, with binary clauses padded using the next cyclic position in both signs. Both settings of the ninth bit are eligible with one pin. Its negative setting alone is an autarky, leaving the original eight positions, where no single pin starts propagation or is an autarky. Its positive setting forces everything. Both schedules merge.

## One parity for every step

Assign each trigger list to slots one through $k$ in order. Use the same uniform $k$ bits to select slots in every list. On the all-zero draw use a fresh fair parity over all deleted positions instead. Independently include a fair parity on the remaining variables. The returned answer is the parity of the selected original variables, ignoring the signs of the pins.

At a merger the difference across all trigger lists is a nonzero vector on the slots of a **single** step. Exactly half the draws detect this vector. The zero draw gains a further half on its own mass because the deleted positions contain all differences. Thus the exact probability is

```math
   \frac12+2^{-k-1}.
```

With one slot always choose it and obtain certainty. Without a merger the residual still has the two solutions and their unaltered differences. The independent fair parity there gives exactly one half. Any other reliable bit chooser on this residual can also be used. Its values cancel on a merger because the residual projections agree.

The [program](../experiments/a_common_parity_for_public_clause_resets.py) can take disjoint eligible assignments checked on one formula in a single batch. A row used to propagate a value in one such assignment cannot be touched by another. A literal made true by the second assignment could never have been falsified by the first, whose domain is disjoint. Thus deleting in any order preserves each derivation and assignment.

## Giving a nonlinear correction the right weight

For a single reset, order its $k$ starting positions and divide them into $`r=\lceil k/h\rceil`$ nonempty blocks of size at most $h$. Use a table on just one block. Give block $j$, numbered from zero, weight $`2^j`$. For a ticket in that block, return the OR of deviations from its known pin values, added modulo two to a fair parity on the **earlier** blocks. At a merger one word has exactly the known values. If $i$ is the first changed block, earlier tickets miss, those at $i$ hit and later tickets hit with probability one half. The excess of hits over misses summed over tickets is

```math
  2^i-\sum_{j=0}^{i-1}2^j=1 .
```

For multiple resets concatenate their ticket lists. On a ticket for one reset, include a fresh fair parity on all positions **outside its whole assigned domain**. At a merger all tickets for the other resets therefore have zero mean advantage. With $W$ total tickets the ideal success at a merger is

```math
  \frac12+\frac{1}{2W},\qquad
  W=\sum_j\left(2^{\lceil k_j/h\rceil}-1\right)
```

where $`k_j`$ is the number of pins on reset $j$. Round $W$ up to the next power of two, including $W$ itself if applicable, and use fair full parity on padding. This gives the same formula with the rounded denominator on a fixed clock. If there are no tickets, use fair parity. If the simpler shared slots above give a stronger lower bound, use those instead. Neither choice depends on knowing whether a merger occurred.

The [second program](../experiments/one_corrected_block_with_a_known_reset_value.py) constructs the actual dense mask, positions and table for any ticket, using zero-based positions at the cut interface. It implements the fixed-clock version. On arbitrary inputs where a reset is missing, the fallback keeps the fair guarantee. There is no uniform positive excess without a further hypothesis.

## What can be learned from the trigger value alone

There is a matching upper bound in a precise information model. Give a chooser one known word on $k$ trigger coordinates. The other can differ on any nonempty subset. All further positions, if present, are common constants. The chooser gets no other data depending on that subset. It can use any distribution on parity plus functions of at most $h$ positions. Assume $`1\le h\le k`$.

Grant the [independent rare activations argument](what-a-separating-parity-with-a-constant-correction-would-compute.md) in the two-word search reduction. Here we can tune the masses to an exact real number. Translate the known value to zero. Independently flip each coordinate with probability $`1-2^{-1/h}`$. For any fixed cut, average its sign of agreement before excluding the zero change. On the touched coordinates absorb the linear part into the table. With probability at least half none changes, so the mean sign is nonnegative. The other coordinates contribute an independent product of nonnegative parity means. The zero change, of probability $`2^{-k/h}`$, always agrees. Conditioning it away, the average separation is at most

```math
  \frac{1}{2(1-2^{-k/h})}.
```

The same bound holds after mixing cuts. Thus there exists a nonzero change with at most this success. When $h$ divides $k$ the single-reset ticket distribution attains this bound for **every** change. This is the minimax value allowing arbitrary probability distributions, and a supremum with bounded fair tapes by drawing several times before accepting padding. For pure parity take $`h=1`$. In particular the optimal values on eight positions are $`128/255`$ for parity and $`8/15`$ for a two-position correction. This upper bound does not apply to a program using the rest of a formula that depends on the change.

[Lean 4.19](../lean/OneCorrectedBlock.lean) checks the geometric gain and the sign estimate with weights $y$ per flipped bit, where $`0\le y\le1`$ and $`(1+y)^{|J|}\le2`$ for the touched set $J$. Use $`y=2^{1/h}-1`$ and divide by the total mass $`(1+y)^k`$. The [search capture](../metrics/lean-search-benchmark/captures/minimax-reset-characters.json) concerned weighted signs. The uniform character identity from the earlier direction test does not give this weighted bound. The independent review's [finite uniform comparison](../lean/HiddenEqualityCut.lean) uses the same splitting idea with one distinguished letter. We use `Fintype.prod_sum` on real weights, including the boundary mass when $`h=2`$. The declarations `gain`, `mass` and `bound` passed at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The propagation and schedule arguments above are mathematical.

## Physical checks

The [order check](../experiments/checking_every_order_of_a_public_parity_reset.py) used every subset of the eight signed clauses on three positions and 12,000 seeded subsets on four. It retained all 1,980 formulas having exactly two words. Across one and two starting pins it counted 56,633 maximal schedules with trigger multiplicity. With a single pin 1,979 formulas admitted a merger. With two pins all did, and 713 allowed all three nonzero differences in the two slots, depending on order. No formula at a fixed budget admitted both a merging and a nonmerging maximal schedule. The nine-variable failure of residual uniqueness was verified separately.

On the two signed [unequal-dimension layouts](why-an-affine-symmetry-can-fix-both-public-words.md#tests-on-the-signed-formulas), propose the falsifying values of each signed pair occurring at least 32 times among the remaining ternary clauses. Check disjointness and all propagation and autarky conditions, then continue greedily. No reader input gives the groups, shifts, original coordinates or trigger values.

| Printed positions | Initial clauses | Shortened clauses | Two-pin assignments taken | Positions deleted in batch | Remaining binary clauses |
|---:|---:|---:|---:|---:|---:|
| 13,527 | 42,378 | 28,110 | 12 | 13,524 | 6 |
| 228,666 | 1,035,267 | 636,180 | 324 | 228,663 | 6 |

In both cases three old variables remain, and one pin resets them all. The common two-slot test gives $`5/8`$ without using this last observation.

A smaller test hides 5, 19 or 61 groups of three variables of even parity. Each variable implies a literal in a separate unique payload shared among the groups. Under the payload, one group has exactly two enabled variables, and the others have just one each. There are two words, differing on the two enabled variables of that group. The reader looks for triples carrying four rows and tries signed pins on their first two positions. For this control keep only assignments confined to those three names. A larger assignment can sometimes expose the payload. All 27 signed tests gave the stated $`5/8`$, nine for each nonzero pair of slot differences. The residual sizes were 8, 16 and 32.

For the nonlinear test, a group has eight tags. Each tag implies its own payload literal, and a true tag together with any enabled literal forces the corresponding tag. Hence either all tags are off, or exactly the enabled tags are on. Only one group has any enabled tags. The reader proposes pin values by the less frequent literal's **variable** in each binary row, setting that literal true. Group these proposals by joint occurrences in ternary clauses and check each by propagation. This heuristic is used only to propose resets, so mistakes need no recognition oracle.

| Signed input | All changes and locations | Tickets | Ideal success | Fixed-clock success |
|---|---:|---:|---:|---:|
| 16 positions and 128 clauses | 255 | 15 | $`8/15`$ | $`17/32`$ |
| 32 positions and 272 clauses | 765 | 45 | $`23/45`$ | $`65/128`$ |

Each result used the actual mask at each ticket, pairing the tapes of any differing position with a fair coefficient. Dummy evaluations checked the recovered truth tables. For the one-group upper bound all 114,688 choices of a pair of addresses, four-entry table and eight-bit mask gave nonnegative signed weight in $`\mathbb Z[\sqrt2]`$, with 14,336 equalities. These counts include equivalent representations.

```sh
python3 -B experiments/checking_every_order_of_a_public_parity_reset.py
python3 -B experiments/one_corrected_block_with_a_known_reset_value.py
cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OneCorrectedBlock.lean
```

These examples change the construction on actual signed clauses. In particular logarithmically many recognizable pins in one list cost an inverse-polynomial advantage. The exponent depends on the list length divided by the correction budget. The [rare-tag challenge](what-a-separating-parity-with-a-constant-correction-would-compute.md#a-collision-control-for-the-receiving-algorithm) selects its logarithmic multiplier **after** the required advantage exponent, and dormant ties must be charged. The anchor-only minimax strategy alone cannot supply that step.
