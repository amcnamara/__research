# When two correct prime draws give a false cover

Each prime can receive **its entire intended random list**, with independence across all blocks of that list, while the pair makes every formula look feasible at either first answer. Even on the exact bounded fair-bit clock both marginal laws can be preserved and the failure probability can exceed $`1-2^{-N}`$.

This is a counterexample to checking the two random sources separately in the [fixed formula family](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md). Both ordered support tests still pass. The [independent-draw proof](certifying-linear-check-support-at-both-demand-primes.md#pricing-the-new-pairs) remains valid for its original joint law. The [earlier false covers](false-covers-with-certified-constant-and-distinct-multipliers.md) had a defect visible at a single prime. Under the coupling here either such defect is exponentially unlikely. The random objects are the evaluation multipliers. The [complete single-prime assignments](when-honest-prime-solutions-agree-on-every-small-shared-set.md) concern a different distribution after the checks have been chosen.

## A transport on nonzero symbols

Consider one ternary and one quinary vector of length $s$, with $`s\ge1`$. Pair any subset of the digits of the first with distinct digits of the second. At each paired position forbid one specified pair of values. There is an integer table supported on the allowed vector pairs, excluding the all-zero vector on **each** shore, with row mass $`5^s-1`$ and column mass $`3^s-1`$.

First keep both zero vectors. Independently at each paired digit, permute the forbidden cell to the upper left and use the joint probability table

```math
\frac1{120}
\begin{pmatrix}
0&10&10&10&10\\[0pt]
12&7&7&7&7\\[0pt]
12&7&7&7&7
\end{pmatrix}.
```

Each marginal is uniform. The two distinguished hits have probabilities one third and one fifth, with joint probability zero, hence correlation $`-1/\sqrt{8}`$. Given both hit indicators the two digits are independent and their conditional laws depend only on the respective indicators. Thus the maximal correlation is $`1/\sqrt{8}`$. Unpaired digits are independent uniform.

By [Witsenhausen's product theorem as stated by Anantharam et al., Theorem 2](https://arxiv.org/pdf/1304.6133#page=4), the same upper bound holds for the two full vectors. Equivalently, the normalized probability matrix is a tensor product with top singular value one. Each singular value after the first uses at least one factor bounded by $`1/\sqrt{8}`$.

Now delete both zero vectors. Suppose two nonempty subsets of sizes $a$ and $b$ have no allowed pair, with complement sizes $u$ and $v$ in the remaining alphabets. Each vector had at least two partners before deletion, so $u$ and $v$ are positive. In the original product law, the two membership indicators have joint probability zero. Squaring their correlation gives the first inequality below. The second uses the positive complement sizes.

```math
 8ab\le (u+1)(v+1)\le4uv,\qquad
 a(b+v)\le(a+u)v .
```

Use as second subset the non-neighbors of a set of rows. The last inequality says its row demand fits into the neighboring columns. Empty sets or no non-neighbors satisfy the capacity inequality directly. Integer max flow gives the claimed table, for example by duplicating the rows and columns by their respective masses and applying Hall. Enumerating the graph and finding the table take $`2^{O(s)}`$ operations.

## A full pair of lists

Use the unchanged parameters of the [certified print](false-covers-with-certified-constant-and-distinct-multipliers.md#the-two-retained-layers). There are $d$ source blocks, $`D=256d`$ blocks overall, $`m=4000\lceil\log_2(D+1)\rceil`$ digits per block, $`N=Dm`$ and $`s=99m/100`$. At each prime $`q\in\{3,5\}`$ the upper section $`J_q`$ uses standard units supported on $`S_q`$. The two supports can differ. Split the all-ones block as

```math
             \mathbf1=y_q+J_q(z_q),\qquad y_q\in B_q.
```

The upper symbol $`z_q`$ is nonzero because each word of $`B_q`$ has a zero. Install the same $`y_q`$ in every block using free local choices and a constant lower polynomial. It is one off the upper support.

1. On the first $d$ blocks independently sample all nonzero multipliers at both primes uniformly. At prime $q$ interpolate an upper polynomial $f$ with values $`z_q/a_i`$ at these points, where $`a_i`$ is the sampled multiplier. Start with degree below $d$ and add a scalar multiple of the monic polynomial of degree $d$ vanishing on these points. Each padding point rules out one scalar if $f$ must stay nonzero there. There are more available scalars than padding points. Choose the first allowed scalar. The original budget includes at least $`d+1`$ complete coefficients because

```math
       (d+1)s+n+1\le31N/4000 .
```

2. On each padding block independently sample the two **scaled upper values** from the integer table above. Pair exactly the digits at the same physical position of $`S_3\cap S_5`$. At each such position forbid the pair of negatives of the two entries of $`y_q`$. Elsewhere at least one word is already one. Call the symbol sampled at one prime $h$ and set the actual multiplier to $`h/f(\alpha_i)`$ at evaluation point $`\alpha_i`$.

3. Conditional on the entire source prefix at both primes, the padding multipliers at either prime separately are independent uniform nonzero symbols. Indeed each division is a fixed bijection. Thus each entire list has precisely the original product law. The new words equal one on every source position and have no common zero on padding.

Every draw passes the same deterministic support checks, with kernel dimension $`N/100`$ and every nonzero check supported on more than $`N/262144`$ positions. No evaluation rows or partial coefficients change. Field operations, evaluation, interpolation and integer transport are polynomial in $D$ with these logarithmic symbol lengths.

Take the formula with all eight signed clauses on each triple, and ask one live query with all other queries neutral. This formula is false. At both primes set the old padding scalar to zero and all old variable values to $`b-1`$ for marker $b$. On the source blocks this gives exactly the [nonzero residue table](false-covers-with-certified-constant-and-distinct-multipliers.md#identity-multipliers), including the inactive alternative for every clause. On padding the two new words already suffice. This works for both marks, every single query and every activation pattern on the same pair of lists. It does not assert that arbitrary mixed histories work. For each position combine the entries by Chinese remaindering to $`1\le w\le14`$, use $`59+w`$ positive signed terms, and apply the [token and packet lift](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials) to the checks of this draw. The two complete assignments may differ.

## What separate tests can detect

The [one-active-polynomial estimates](certifying-linear-check-support-at-both-demand-primes.md#pricing-the-new-pairs) each use randomness at only **one** prime. The inactive polynomial is identically zero, so the other multiplier list is irrelevant. The probability of any such cover, allowing the full old envelope, is therefore still below $`2\cdot2^{-9N/10000}`$ under the ideal coupling. If both polynomials are zero the earlier common-zero argument applies. With the complementary high probability the false covers of the inconsistent source necessarily use both upper layers.

There is a direct stronger bound for a single word covering the padding. With zero upper polynomial, some old-zero padding block belongs to $`B_q`$ and has a zero. Otherwise more than $`(255/256-1/100)D`$ padding blocks are active, giving at least $`97N/100`$ independent tests before conditioning the upper symbols to be nonzero. Union over the enlarged message space of dimension at most $`101N/10000`$. The probability at one prime is at most

```math
 q^{101N/10000}2^D(1-1/q)^{97N/100}
 \lt 2^{-2700N/10000}.
```

Here $`D\le3N/10000`$ and the remaining integer comparisons are in the checker. The bound allows arbitrary old symbols at the source and the original free padding scalar.

Any pair of separate tests with rejection probabilities summing to less than one under their intended marginal laws accepts some bad pair, by the union bound on the coupling. Subtract the preceding exceptional probabilities if one also requires the absence of unilateral covers. This is a statement about two individual acceptance conditions. A joint test can use dependence.

## The fair clock

The integer table has total mass $`R=(3^s-1)(5^s-1)`$. One uniform integer below $`M=R^D`$ supplies the entire ideal coupling. Use its first $d$ radix digits as independent pairs and decode each remaining digit by the cumulative integer weights of the table. Exact rejection sampling takes fewer than two attempts in expectation.

For the original clock of $`\lceil\log_2 M\rceil+N`$ bits, change only the complete cycles of length $M$. Leave the short final cycle exactly as in the old mixed-radix enumeration, using its original ordering. On a complete cycle the number of preimages of each whole single-prime list is unchanged. On the tail even the pairs are unchanged. Thus the two original bounded-clock marginal distributions are exact. The chance of a pair with the false-cover property is at least the mass of the complete cycles, strictly greater than $`1-2^{-N}`$. In the separate-test consequence use this lower bound in place of one. The original independent sampler has error at most $`3\cdot2^{-9N/10000}+2^{-N}`$. Both use a worst-case linear number of fair bits.

## Verified controls

```sh
python3 -B experiments/coupled_demand_multipliers_with_correct_prime_laws.py
python3 -B experiments/check_joint_failures_of_the_two_prime_multiplier_laws.py
lean --trust=0 -DwarningAsError=true lean/PuncturedDemandTransport.lean
```

The [transport and sampler](../experiments/coupled_demand_multipliers_with_correct_prime_laws.py) at `598f33954` check all 257 forbidden lists at lengths one and two up to the order of the paired digits, including unequal supports. The [replay](../experiments/check_joint_failures_of_the_two_prime_multiplier_laws.py) at `b77b5c8e4` checks the growing constants and all first-query residue alternatives on 4, 5, 8 and 12 names. The large matrices and physical signed words are mathematical constructions.

In the scaled example, 26 blocks of seven digits have two source blocks and twelve padding blocks of each kind. The upper sets are $`(0,1,2)`$ and $`(1,2,3)`$. The corrections to the two initial interpolants are one and two, multiplying the degree-two vanishing polynomial. Both 136-row matrices pass the inclusion check at support four. The pair has respectively 19 and 16 zeros, disjoint. All $`3^{11}=177147`$ and $`5^{11}=48828125`$ patterns of the ten retained upper coefficients and the free old scalar fail to cover the 72 upper padding sites at their own prime. The other sections vanish there. These scaled codes test the two layers and the absence of the unary explanation. They do not have the large construction's rate.

On the separate 20-bit clock with two blocks, 28 complete cycles and 16,384 unchanged tail indices, the original sampler gives 961,190 padding covers and the coupled sampler 1,047,206. All 64 ternary and 576 quinary list counts are unchanged. This counts the specified padding witness on a small model, without encoding a false formula in those two blocks.

[Lean 4.19](../lean/PuncturedDemandTransport.lean) checks `odds`, `capacity`, `identical`, `joint` and `fullCorrection` with trust zero and at most `propext` and `Quot.sound`. The capacity proof assumes the correlation inequality and degree premise. The spectral argument, integral transport construction, field interpolation, large signed lift and error bounds are mathematical.
