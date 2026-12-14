# A false demand cover on every fair tape

December 14, 2026. Independent audit and extension of [the two prime laws](when-two-correct-prime-draws-give-a-false-cover.md) at `99e692d11`. An unchanged last partial period gave a false cover with probability above $`1-2^{-N}`$. The same number of fair bits suffices for a false cover **on every tape**. In the original paired radix order both source prefixes remain fixed tape by tape, and their joint distribution with either entire multiplier list stays exact. The result applies to the stated first-query construction on the false formula. It gives no extension to arbitrary histories or arbitrary [joint block probes](how-many-joint-block-reads-can-miss-a-false-cover.md).

## The two different clocks

Use the [certified parameters](certifying-linear-check-support-at-both-demand-primes.md#pricing-the-new-pairs). There are $d$ source blocks and $`D-d`$ padding blocks of length $m$, with $N=Dm$ and $`s=99m/100`$. Each block has one nonzero multiplier in each of the two fields of orders $`3^s`$ and $`5^s`$. Set

```math
 n_q=q^s-1,\qquad R=n_3 n_5,\qquad M=R^D,\qquad L=\lceil\log_2 M\rceil+N,\qquad 2^L=CM+T,\qquad 0\le T\lt M.
```

In an original complete period all multiplier lists are uniform, independently at the two primes. The original bounded clock reduces an $L$-bit integer modulo $M$ and uses the specified mixed radix. Its incomplete period can bias whole lists. Our reference for equality is this actual bounded clock.

Grant the original field interpolation and signed lift. At prime $q$, the local and lower sections supply a common vector $`y_q`$. Write $`\mathbf 1=y_q+J_q(z_q)`$ with $`z_q\ne0`$, where $`J_q`$ embeds the $s$ digits at distinct unit positions. The two embeddings may differ. Given the first $d$ multipliers $`a_i`$, interpolate the upper polynomial $f$ to take values $`z_q/a_i`$, then correct it without changing those values to avoid zero at all padding points. Sampling a nonzero scaled symbol $h$ at a padding block means setting the multiplier to $`h/f(\alpha_i)`$. This bijection is fixed given that prime's source list. The resulting word is all ones on the sources and $`y_q+J_q(h)`$ on this padding block.

A common zero is possible only at a shared position of the two embeddings. At this position exactly one pair of digits is forbidden, the negatives of the two lower entries. The digit pairs are disjoint because each embedding is injective. A symbol is **safe alone** if its word has no zero anywhere, including the positions belonging to its embedding alone. The number $`U_q`$ of such nonzero symbols is at least $`(q-1)^s-1`$.

## Reserve some pairs and still fill the table

Use $`n_5`$ copies of each ternary symbol and $`n_3`$ copies of each quinary symbol. Preassign

```math
 K=\min\left\{U_3\left\lfloor n_5/4\right\rfloor,\ U_5\left\lfloor n_3/4\right\rfloor\right\}
```

pairs in which *both* symbols are safe alone. Simply cycle through each safe list separately. No symbol has lost more than a quarter of its copies.

Here is a direct capacity proof including the loss. Generate the remaining symbols in digit order, processing paired digits together before unpaired digits. With uniform nonzero symbols, conditional on a possible prefix at one prime, any specified next digit has probability at most $`1/(q-1)`$. Indeed if the prefix is all zero and $j$ digits follow this next digit, there are $`q^{j+1}-1`$ possible completions and at most $`q^j`$ with the specified digit. Otherwise the digit is uniform. Weighting each symbol by its remaining fraction in $`[3/4,1]`$ inflates the conditional bound by at most $`4/3`$. Thus the two forbidden probabilities, even after both prefixes have been fixed, can be taken to sum to at most

```math
 \frac43\left(\frac12+\frac14\right)=1.
```

At each paired step use the prescribed conditional digit probabilities of each arm given its own prefix. Put the forbidden intervals at opposite ends of a common unit interval, and fill the other digit intervals in any order. Use a fresh uniform point for this argument. The marginals remain correct by induction and no forbidden pair occurs. Finish any unpaired digits from their conditional laws. This is a fractional coupling of the residual counts after multiplying probabilities by $`R-K`$. Therefore every subset of left copies has at least as many allowed right neighbors as its size, by summing the transported mass. A perfect matching gives the integer table. The [implementation](../experiments/pairing_every_fair_tape_of_two_punctured_prime_lists.py) finds augmenting paths on residual edges with the first $K$ entries fixed. It uses no real random draws. Taking no reserve gives an elementary proof of the original punctured transport as well.

For $`s\ge6`$ both multiplicities exceed twenty, so the floor of their quarter is at least a fifth. Consequently

```math
 \frac K R \ge \frac{1-2^{-s}}{5}\left(\frac23\right)^s \ge 2^{-s}.
```

For the last inequality multiply by $`2^s`$ and check $s=6$ before increasing $s$. The printed parameters satisfy this bound by a wide margin.

## Exchange complete lists with the tail

First construct a preliminary pair at each tape. On every complete period retain the independent pair of symbols on the first $d$ blocks. Use the new integer table indexed by each successive digit of radix $R$ on the padding, followed by the field divisions. On the incomplete period retain the original pairs in the original order. On a complete period, fixing the joint source prefix leaves all combinations of padding digits equally frequent. At each prime separately they give independent uniform nonzero multipliers. Hence the preliminary pair has the exact bounded-clock law for the joint source prefix together with either entire arm.

Call a complete-period position a donor if every padding index is among the first $K$ slots. Each donor can cover padding with either arm alone. The number of donors across the complete periods satisfies

```math
 C R^d K^{D-d}\ \ge\ M\,2^{N-s(D-d)}\ \ge\ M\ \gt\ T,
```

since $`C\ge2^N`$. The same construction works for smaller examples whenever the leftmost count is at least $T$.

For each tail index $`0\le j\lt T`$, unpack $j$ using first $d$ digits of radix $R$, then $`D-d`$ digits of radix $K$. Use the remaining quotient as the complete period number and reinterpret *all* the digits in radix $R$ to obtain the offset in that period. This selects distinct donors. Conversely a donor has a rank by the reverse calculation. Pair it with the corresponding tail index if its rank is below $T$. Fix all other positions. This is an involution computable using integers with $O(N)$ bits. The local table costs $`2^{O(s)}`$ operations, polynomial in $D$ because $`s=O(\log D)`$. The sampler uses exactly $L$ fair bits.

Exchange the **whole quinary multiplier list** across each tail and its assigned donor. The new tail outcome has the donor's quinary arm. The new donor outcome retains its own ternary arm. Each covers the padding, and each complete arm still interpolates on its own source prefix. Untouched outcomes already covered. The exchange permutes the list of quinary outcomes. In the paired radix convention of [the original sampler](../experiments/coupled_demand_multipliers_with_correct_prime_laws.py), the first $d$ blocks occupy the fastest digits. Each exchange has the *same* joint source prefix because $`M`$ is a multiple of $`R^d`$. Both sources remain unchanged pointwise. This proves the stronger joint-prefix assertion. Either choice of the faster prime within a block works if kept consistent with the original tape order.

By the [first-query lift](when-two-correct-prime-draws-give-a-false-cover.md#a-full-pair-of-lists) each resulting pair admits both marks on the source with all eight clauses per triple. The original one-sided rarity bounds still apply to the respective marginal laws, with their bounded-clock loss. Exceptional tapes used to complete the exchange do allow one arm to cover padding alone. Since the outcome is bad on every tape, two separate rejection tests whose original rejection probabilities sum to less than one accept some bad pair even when each receives the two source prefixes as well as its own list. This does not contradict soundness under the original joint law.

## Literal comparison on finite clocks

The [independent checker](../experiments/check_every_clock_tail_by_counting_the_prime_lists_directly.py) enumerates neighbors without a flow for all digit matchings and forbidden values at $`s=1,2`$. For nonempty proper ternary subsets $A$, the slack $`n_3|N(A)|-n_5|A|`$ has minimum two on 32 tests and 24 on 129,794 tests respectively.

Take $`s=2,m=3,D=2,d=1`$. The ordered ternary sites are $`(2,0)`$, the quinary sites $`(1,2)`$. The lower words are $`(0,1,1)`$ and $`(1,0,2)`$, giving the single forbidden cell $`(2,3)`$ on ternary digit zero and quinary digit one. The field relations used to check the actual products independently are $`t^2=-1`$ and $`t^2=-1-t`$. Each 22-bit clock has 113 full periods of length 36,864 and 28,672 extra indices. Reserving 24 of the 192 slots gives 4,608 donors per complete period. Here are the counts of padding covers. The last two columns count the displayed single arm succeeding alone and are unchanged for all three laws.

| Faster prime | Original | Unchanged tail | Exchange | Ternary alone | Quinary alone |
|---|---:|---:|---:|---:|---:|
| Three | 3,866,623 | 4,192,063 | 4,194,304 | 2,097,152 | 2,796,208 |
| Five | 3,866,624 | 4,192,064 | 4,194,304 | 2,097,160 | 2,796,204 |

All 64 ternary and 576 quinary list counts, also grouped by the opposite source, match the original for each order. Reversing the radix order on the tail alone moves 5,888 tapes of marginal mass on **each** prime. With six blocks and two sources the 64-bit test includes prescribed initial values $`1,-1`$ so that $`1-2t`$ vanishes at a padding point in each field. Both interpolation corrections are nonzero on the designated donor and its partner. These are scaled clock controls. The argument on the full signed carrier uses the parent's mathematical lift.

The [Lean file](../lean/FullPrimeClock.lean) at `807e998b4` proves `count_involution`, `swap` and `withContext`. Given the involution, coverage off the tail, unilateral donor guarantees and invariance of the context, these give coverage and both full-list multiset identities. The size, digit, interpolation and runtime arguments above remain mathematical. The indexed search for a whole-list permutation on a tail returned local pair and row reorderings. The direct proof instead transports counts through the involution. The parent `PuncturedDemandTransport.identical` applies to the preliminary cycles.

```sh
python3 -B experiments/check_every_clock_tail_by_counting_the_prime_lists_directly.py
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/FullPrimeClock.lean
```

The Lean run reports `propext` for `count_involution`, with `Classical.choice` and `Quot.sound` also used by `swap` and `withContext`.
