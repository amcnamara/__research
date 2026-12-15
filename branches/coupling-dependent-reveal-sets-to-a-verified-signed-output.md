# Coupling dependent signed reports by a flow

**Result.** In the [single-report model](preparing-a-verified-witness-from-the-signed-public-input.md#what-a-single-report-can-change) with access to the remaining control bits, independent switches can each expose several target bits. The exposure events for the targets can therefore be dependent. For the signed clause class below, a polynomial calculation decides whether the optimal probability of a verified word is one. On success it constructs the controlled preparation and its inverse without listing exposure sets. This tests exact preparation before amplification. The direct reader is still cheaper for SAT search.

The decisive quantity is the **negative logarithm of the probability that no control fires**. A control that fires with probability one quarter contributes $`\log_2(4/3)`$ units, and can split them among targets. Five such controls can serve two target bits even though assigning disjoint sets to them would require six.

## Information and signed tests

The public input consists of signed proper triples with arbitrary site signs and order, a query site and optionally a pin. Identify a set $L$ of target sites by a public rule, and call the remaining sites $R$. Require that the reduced instance without the target clauses has one solution $`w_R`$ obtained by the [two signed trials](reading-one-forced-bit-through-private-demand-blocks.md#one-direct-signed-decision). Substitution gives one required value $`w_j`$ for each target $j$. The switched examples below have this property before any query pin. The procedure attempts the same word on both pins and checks the original conjunction and the requested pin at the end. Failed structural checks can stop with failure.

A control $i$ is one or two signed literals of $R$. It fires when all its literals are false. The distinct controls have disjoint underlying sites and a consistent sign on each. At uniform input their absence probabilities $`q_i`$ are respectively $`1/2`$ and $`3/4`$. A target is exposed exactly when at least one of its incident controls fires. Each incidence is realized by one of these proper clause groups. Here $l$ is a signed target literal and $h$ is an auxiliary literal in $R$.

* One control literal $a$ uses $`(a\lor h\lor l)`$ and $`(a\lor\neg h\lor\neg l)`$. Whatever $h$ says, exactly one of the two clauses tests the target when the control fires.
* Two literals $a,b$ use $`(a\lor b\lor l)`$.

No other clause sees a target. For each target group the controls of a single clause mean the two literals outside the target. When those two are false, the report bit and the known orientation determine the target bit. In a paired group the auxiliary need not be private. When no incident control fires the whole report is independent of that target.

The circuits start uniformly on the actual sites. While preserving the computational word they may use arbitrary coherent work controlled by the word on $R$ and the vector of individual violations. The final mixer commutes separately with each target $X$. Exact success refers to ideal controlled rotations. We price finite precision below.

## The exact criterion

Let $`N(U)`$ be the controls incident to at least one member of $`U\subseteq L`$. Then exact success is possible if and only if

```math
 \prod_{i\in N(U)}q_i\le 2^{-\lvert U\rvert}
 \qquad\text{for every }U\subseteq L. \qquad (1)
```

Indeed, the pre-mixer spectral label $S$ is a subset of the exposed sites, by conditioning on a computational value of $R$. Its marginal survives the mixer. Success one at a specified target word forces the measured target state to be precisely that word, hence its $X$ labels are uniform. No exposure on $U$ implies no label there. This proves necessity. It also holds for limiting success one by continuity. A dead pin gives zero success directly.

For sufficiency, put a supply of $`-\log_2 q_i`$ at each control. Give each target demand one. Route the supply over incidence edges, sending the unused part to a discard column. The usual capacitated cut condition is (1). If $`f_{ij}`$ denotes the routed amount, define the absence factors $`z_{ij}=2^{-f_{ij}}`$ on positive arcs, including discard. They obey

```math
 \prod_j z_{ij}=q_i,\qquad
 \prod_i z_{ij}=1/2\quad(j\in L). \qquad (2)
```

Imagine independent flags on the arcs, each absent with probability $`z_{ij}`$. The row ORs have the input trigger law. The real column ORs are independent fair bits, and a column can fire only at an exposed target. This is the desired coupling. Equations (2) also supply the coherent erase operation.

## How to find the factors exactly

Let $k$ be the number of quarter-probability triggers and let $`c=\log_2(4/3)`$. For $`1\le a\le k`$ compute $`b_a=\lfloor ac\rfloor`$ by integer comparisons of powers of three and two. No positive multiple here is integral. Take the midpoint of the intersection

```math
 \bigcap_{a=1}^k
 \left(\frac{b_a}{a},\frac{b_a+1}{a}\right).
```

Use $`1/2`$ as a dummy value when $k=0$. The substitute $`c'`$ has denominator at most $`2k^2`$ for $`k\gt0`$. It preserves the sign, including zero, of every difference between the total supply of a subset of rows and an integer. Clear denominators. An ordinary integral maximum flow now decides (1), even though the logarithm is irrational.

Balance the flow with a discard column and delete cycles in its positive bipartite support. Add and subtract the same amount alternately around the cycle until a subtracting edge hits zero. This preserves all totals and removes at least one edge each time.

On the resulting forest return to the true supplies. Each component not containing the discard column is still balanced by sign preservation. In the remaining component adjust discard to the total true surplus. If there is no discard column, the true surplus is zero. For each tree edge use the side cut off by deleting it that omits discard, taking either side if both do. Its net supply determines the directed edge flow, positive by the same sign test, with the sign reversed if the chosen side contains the column endpoint. These cut differences solve the balance equations, for example by removing leaves one at a time. Thus every positive arc factor is a product of the $`q_i`$ on one side times two to the number of real columns there, or its reciprocal. Numerators and denominators have linear bit length. No real logarithms or precision-dependent flow comparisons are needed.

For a total of $N$ site and clause records, the scaled flow has $`O(N)`$ arcs and $`O(N^3)`$ total supply. Even unit augmentation takes polynomial time. Cycle deletion and the independent side searches use polynomial work on polynomial-bit integers. The checked implementation uses Edmonds–Karp.

## Implementing and erasing the coupling

1. On uniform raw controls compute the true triggers. For each row, coherently prepare its independent arc flags conditioned on their OR being the trigger. All amplitudes in this step are nonnegative. OR zero requires only the zero string. For OR one, until the first hit prepare the next bit with probability

```math
 \frac{1-z_s}{1-\prod_{a\ge s}z_a}
```

of being one, where $s$ is its position in the row and the product includes that position. After the first hit use the independent probabilities. This is a controlled rotation on a fresh qubit, with the test for a preceding hit made reversibly and then erased. The last required hit is deterministic. [The rational calculation in Lean](../lean/SignedTriggerSplit.lean) proves that multiplying by the OR probability gives exactly the original product mass of each branch, including the all-zero and empty cases.

2. Let $S$ be the set of real columns with a hit. For each such column evaluate a firing clause on the original word and phase by minus one exactly when the target disagrees with its required bit. Choose the first firing control using $R$ and the two non-target literals. Reverse the polarity of its individual report bit if necessary. Uncompute the report, chosen clauses, columns and trigger scratch, leaving the arcs. Thus the tested sites now have the $X$ label $S$ with coefficient sign

```math
 (-1)^{\sum_{j\in S}w_j}.
```

There is no remaining phase depending on the control address. No target was read outside its violation reports.

3. Conditional on the arc string, the raw controls in each row are still uniform on the addresses giving that row OR. The support is disjoint between rows. The row probabilities in (2) cancel the normalization factors from step one. Use the arc OR to invert this constant-size conditional uniform preparation in each row, clearing the raw controls. Clear unused plus sites by Hadamards and write $`w_R`$. The control work has now disappeared, leaving the product square-root weights of all arc strings and the signed label from step two.

4. In a sector with fixed $S$ the arc weights instead factor by **columns**. For real columns invert the same conditional sampler, controlled this time by the $X$ bit of the target. Erase discard by the unconditional inverse rotations. All arcs return to zero. The marginal amplitude of each label is $`2^{-\lvert L\rvert/2}`$ with the sign above. This is exactly the desired computational word on $L$. Steps three and four preserve all the target $X$ sectors. They can be inverted by reversing the circuits.

The preprocessing knows the probability lists. Their products, conditional rotation probabilities and complements are rationals of polynomial bit length. All OR circuits and searches for active rows can be implemented by at most quadratic many elementary gates with the indexed input fixed. An extra phase and its uncomputation use the same violation vector. There is no repetition until acceptance. To obtain state error $`\epsilon`$, divide it by an upper bound on the number of gates, synthesize each rotation to that tolerance and telescope the operator errors as in the [fixed-size synthesis comparison](preparing-a-verified-witness-from-the-signed-public-input.md#attainment-and-the-effect-of-one-translation). Computing rotation entries to the required accuracy, including square roots near zero, costs polynomial time in $N$ and $`\log(1/\epsilon)`$. This gives a bounded attempt with inverse polynomial or smaller error. Full verification on the unchanged signed triples remains exact. Use the same bounded preparation, inverse and final pin test on each dead trial.

## Equal marginals, unequal costs

Here are three groups of four targets. Give each target two fair control literals, joined by the following incidence patterns. Each exposure probability is $`3/4`$.

| Controls used by the four targets | Probability of no exposure | Best verified mass |
|---|---:|---:|
| Four disjoint pairs | $`1/256`$ | $1$ |
| The four edges of a simple cycle | $`1/16`$ | $1$ |
| Four copies of one pair | $`1/4`$ | $`(1+3\sqrt5)^2/64`$ |

In the second row, each control can serve the edge clockwise from it. In the last row, (1) fails. For $m$ copies of that last group with distinct controls between groups, even a mixer acting jointly across the entire instance has optimum

```math
 \left(\frac{(1+3\sqrt5)^2}{64}\right)^m. \qquad (3)
```

To see this, weight labels by the number of groups in which they are nonempty. This is at most the number of exposed groups for each control word. The [joint overlap bound](../lean/SignedViolationVisibility.lean) with $`t=\sqrt5`$ gives

```math
 \left[\left(\frac14+\frac34 t\right)
       \frac{1+15/t}{16}\right]^m .
```

For equality use the empty label on a hidden group and a uniform nonempty label on each visible group. The group masses are $`1/4`$ at zero and $`1/20`$ for each other label. The same phase operation applies, since every site in a visible group is exposed. Given the $X$ labels the controls are uniform on either the three activating patterns or the one inactive pattern. Clear them and erase a copy of the chosen label using the $X$ labels themselves. This attains (3). These are independent groups of controls on a connected signed switch, with no independence required of the final mixer. A polynomial number of bounded amplification steps or restarts keeps exponentially small verified mass by the [common clock bound](preparing-a-verified-witness-from-the-signed-public-input.md#time-and-verification).

At quarter triggers, two targets sharing all five controls have empty probability $`243/1024\lt 1/4`$. A whole allocation would need at least three controls for each since $`(3/4)^2\gt1/2`$. Instead give each two controls, splitting a fifth with absences $`8/9`$ and $`27/32`$. The first column now has absence $`(3/4)^2(8/9)=1/2`$. For the second, increase one of the other absences to $`64/81`$ and send the remaining factor $`243/256`$ to discard. Then $`(3/4)(64/81)(27/32)=1/2`$. The whole construction also works on a ring of such pairs. Give both targets the same four local controls and give them the two different incident boundary controls, one each. Split each boundary control between its two endpoints exactly as above.

Four targets and ten controls show why testing only individual sites and the whole set misses an obstruction. Compare a two-pair ring with a triple sharing five controls and one site seeing five other controls. The total and singleton absence probabilities agree. In the second instance the triple has absence $`243/1024\gt 1/8`$, so exact preparation fails.

## Acquisition, earlier results and checks

[The program](../experiments/coupling_dependent_reveal_sets_to_a_verified_signed_output.py) starts the test with signed and shuffled proper triples. It finds targets as balanced degree-four or degree-five sites, groups the incident rows by the two remaining absolute names and reads the common signed literal of each paired group. It checks the disjoint control supports and the pinned target orientations after solving the reduced switch. In the fixtures, old helpers have degree four with a one-to-three sign split, old edges have degree at least six, and the three pad bits already have degree seven or more. Only the old edges are used as control or auxiliary literals. Thus the public degree rule recovers the tested sites. Neither the hidden permutations nor the exposure graph are inputs. The rows are connected through the original switch.

The [finite Strassen criterion](https://web.vu.lt/mif/s.jukna/EC_Book_2nd/Strassens-theorem.html) grants the equivalence of stochastic dominance and the existence of a monotone coupling. Enumerating its two alphabets would cost exponentially many masks. Under the search terms *random union*, *void probability* and *domination from below*, the close primary comparison is Forsström, Gantert and Steif, [Poisson representable processes, journal Proposition 2.12](https://link.springer.com/article/10.1007/s00440-025-01391-8), also [version 2, Proposition 2.23](https://arxiv.org/pdf/2401.13412v2#page=12). Each trigger selects a fixed neighborhood with the law of a positive Poisson count of mean $`-\ln q_i`$. The cited result gives precisely the log-absence comparison for boxes in a translation-invariant lattice law. [The subsequent finitary coding comparison, Theorem 1.5](https://arxiv.org/pdf/2506.04797#page=3), tests domination in the other direction. We grant the principle and use all cuts on a finite irregular incidence graph. The operations needed here are the small exact numerical representation and coherent conditional erasure. No claim of priority for stochastic domination is intended.

On each of the two public switch signs the direct [affine reader](reading-one-forced-bit-through-private-demand-blocks.md) confirmed the full word and excluded the dead pin on the small inputs. The code uses the simpler signed trial rule directly on the larger controls. It remains cheaper than this preparation throughout.

* The 24-site, 81-clause controls give respectively 256, 16 and 46 supported trigger and label pairs. The shared pair has raw verified probability $`0.92838137289`$ and four-bin rate $`0.38734988915`$. The other two give one on both tests. The wrong answer always gives zero.
* The 22-site, 75-clause example splits the fifth trigger and gives 48 supported pairs, with verified probability one. For each small case the checker compares both orders of conditional preparation in squared amplitudes, all phases from actual violation bits, and each possible output against the original clauses. Rotations have positive square roots, so these equalities suffice for the inverse. The final Walsh sum and clock are checked numerically.
* Both 36-site, 124-clause versions of the proper-subset obstruction passed the expected flow and direct reader comparisons. All $2744$ small weighted three-by-three incidence trials agreed with direct checks of (1), including $247$ positive trials.
* In a 64-pair ring on 988 sites and 3,435 clauses, both signs returned 128 targets, 320 controls and 448 positive arcs including discard. The recorded flow split 106 controls between real targets and used denominators up to 60 bits. The test acquired the plan and checked all its products and the original signed witness. The exponentially large state was not simulated.

The Python run uses NumPy and NetworkX. Four [Lean declarations](../lean/SignedTriggerSplit.lean) pass at trust zero in Lean 4.19. The all-zero lemma uses `propext` only. The others use `propext`, `Classical.choice` and `Quot.sound`. This verifies the branch-weight identity, without formalizing the transport or the quantum circuit.

```sh
python3 -B experiments/coupling_dependent_reveal_sets_to_a_verified_signed_output.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SignedTriggerSplit.lean
```

The construction needs the remaining computational bits to decide which triggers fired. A passing active clause and a disabled one may give the same report. Preparing the phase from the failure pattern alone is a different question. Neither the coupling nor the classical comparison supplies a general SAT search or a consequence of $P=BQP$.
